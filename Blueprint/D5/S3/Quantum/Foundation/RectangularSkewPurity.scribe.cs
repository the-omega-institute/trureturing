using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Foundation;

internal sealed class RectangularSkewPurityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Odd-dimensional real skew blocks reduce the sharp purity of a flat product state.",
        H("Parity in a real two-by-n flat product state"),
        Blocks(
            Describe.Lean(DescribeId.Create("sharp-rectangular-purity"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_purity_sharp"),
                H("Sharp real two-by-n purity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Match the real product statistics of the uniform state on a two-level and " +
                    "an n-level system. The maximum purity is the inverse of n minus " +
                    "the parity of n divided by twice n squared. Conditioning on the two basis " +
                    "levels gives two unit diagonal blocks after scaling. The remaining real " +
                    "skew block is a contraction. Odd dimension forces one zero singular value. " +
                    "Disjoint planar skew rotations attain the bound."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("minimum-rank-at-purity-equality"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_purity_eq_iff_rank"),
                H("Purity reaches the cap at minimum rank"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The flat statistics force trace one. The rank is at least n plus the parity " +
                    "of n, and the state has this rank exactly when it attains the purity cap."))),
                DescribeRole.Theorem)),
        []));
}
