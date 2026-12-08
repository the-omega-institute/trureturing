using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.BellDiagonalCHSH;

internal sealed class DistributionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The conditional Bell-diagonal CHSH distribution.",
        H("The conditional Bell-diagonal CHSH distribution"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("slice-area"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution.volume_slice"),
                H("Area in the plane chart"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Six congruent sectors give the full projected area."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sector-cdf"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution.cdf_eq_sectorCDF"),
                H("Reduction to a single sector"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The spectral score is invariant under permutations. The same factor multiplies the sublevel area and the full area."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exact-cdf"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution.cdf_exact"),
                H("The conditional cumulative distribution"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Below or at the lower support endpoint the sublevel area is zero. At or above the upper support endpoint it is full. Between the endpoints, the line and arc integrals yield the cumulative distribution. The Horodecki criterion identifies the spectral score with half of the optimized spin CHSH value."))),
                DescribeRole.Theorem))));
}
