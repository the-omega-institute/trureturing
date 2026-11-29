using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GroupAlgebra;

internal sealed class PentagonCirculantDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/GroupAlgebra/PentagonCirculant.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The five-cycle circulant has an exact division-free positivity criterion.",
        H("Positive semidefiniteness of the pentagon circulant"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("pentagon-circulant"),
                DeclarationHandle.Create(Prefix + "pentagonCirculant"),
                H("Five-cycle matrix with a common edge weight"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The matrix on Fin 5 is the circulant with first row (1, t, 0, 0, t). "
                    + "The definition of its entries needs only zero and one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("pentagon-circulant-psd"),
                DeclarationHandle.Create(Prefix + "pentagonCirculant_posSemidef_iff"),
                H("Exact positive semidefiniteness criterion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Over a linearly ordered commutative ring with strict ordered-ring laws "
                    + "and trivial star, the matrix is positive semidefinite exactly when "
                    + "0 ≤ 1 + 2t and t² + t ≤ 1. The first condition is automatic for t ≥ 0.")),
                    Paragraph(Text(
                    "The constant vector gives the first inequality. The vector (−1, 1, −t, 0, t) "
                    + "gives the second. For sufficiency, subtract the coordinate sum from five "
                    + "times each coordinate to obtain a vector of sum zero. Multiplying the "
                    + "quadratic form by 25(2 − t) gives a sum of squares in those centered "
                    + "coordinates, a nonnegative remainder with factor 1 − t − t², and a "
                    + "nonnegative constant-mode term. The two inequalities ensure 2 − t > 0."))),
                DescribeRole.Theorem))));
}
