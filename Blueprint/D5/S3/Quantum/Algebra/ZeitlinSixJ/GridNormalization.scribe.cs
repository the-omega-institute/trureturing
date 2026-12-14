using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.ZeitlinSixJ;

internal sealed class GridNormalizationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact weighted orthogonality and normalization of the rational Racah grid.",
        H("Racah Grid Normalization"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("racah-grid-orthogonality"),
                DeclarationHandle.Create("D5/S3/Quantum/Algebra/ZeitlinSixJ/GridNormalization.racah_grid_orthogonality"),
                H("Weighted orthogonality and squared norms"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The grid points are i(i+1) for i from zero through k-1, with weight 2i+1. Distinct Racah ranks have zero weighted pairing. Rank n has squared norm k squared divided by 2n+1, which gives 1 divided by 2n+1 after normalizing the weights to mass one. The same identity gives squared norm one at the single point for k=1.")),
                    Paragraph(Text("The rational recurrence turns the antisymmetric pairing into a telescoping sum whose boundary fluxes vanish. The factorial expression for each Newton term gives self-duality of the value matrix. The weighted value matrix then has diagonal square, and commutation with its square identifies each diagonal entry with the one at rank zero.")),
                    Paragraph(Text("The finite norm and the Racah parameters are described in Books #10412, equation (2) and the weighted norm derivation, and in DLMF 18.25.9–12 and 18.26.3."))),
                DescribeRole.Theorem))));
}
