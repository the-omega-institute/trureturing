using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Foundation;

internal sealed class RectangularSkewPurityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Odd-dimensional real skew blocks reduce the sharp purity of a flat product state.",
        H("Parity in a real two-by-n flat product state"),
        Blocks(
            Describe.Lean(DescribeId.Create("normalized-rectangular-fiber"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_iff_unique_skew_contraction"),
                H("Exact normalized product fiber"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a nonempty n-level factor, scale the state by 2n. Its two diagonal " +
                    "blocks are identity matrices. The upper-right block determines the unique " +
                    "real skew contraction K, and the lower-left block is its transpose. " +
                    "Conversely, each such block matrix gives a normalized state with the " +
                    "uniform real product statistics. Schur elimination gives rank n plus " +
                    "the rank of the positive defect I − KᵀK."))),
                DescribeRole.Theorem),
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
                    "The flat statistics force trace one. The defect has rank zero at equality " +
                    "in even dimension. In odd dimension it has an eigenvalue one and its " +
                    "trace is one exactly when its rank is one. This gives equality in the " +
                    "purity bound precisely at rank n plus the parity of n."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("attained-rectangular-minimum-rank"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_rank_minimum"),
                H("The least rank is attained"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every flat normalized state has rank at least n plus the parity of n. " +
                    "The planar rotation construction attains the sharp purity and therefore " +
                    "also attains that least rank."))),
                DescribeRole.Theorem)),
        []));
}
