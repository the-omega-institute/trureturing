using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class PairedDiagonalRankDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/LinearAlgebra/Matrix/PairedDiagonalRank.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rank formula for paired diagonal blocks.",
        H("Rank of Paired Diagonal Blocks"),
        Blocks(
            Describe.Lean(DescribeId.Create("paired-diagonal-matrix"), DeclarationHandle.Create(Owner + "pairedMatrix"),
                H("Paired diagonal matrix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite index type I and four coefficient functions a, b, c, d on I, "
                    + "the matrix on I ⊕ I has the diagonal blocks diag(a), diag(b), diag(c), diag(d), in row order."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("paired-diagonal-rank"), DeclarationHandle.Create(Owner + "rank_pairedMatrix"),
                H("Pivot and determinant rank formula"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Over a field, suppose every a(i) is nonzero. The rank equals the cardinality "
                    + "of I plus the number of i for which a(i)d(i) differs from b(i)c(i).")),
                    Paragraph(Text("Use an invertible lower and upper block factor to reduce the original matrix "
                        + "to diagonal blocks diag(a) and diag(d − ca⁻¹b). The rank of the diagonal matrix counts its "
                        + "nonzero entries. Multiplication by the nonzero pivots converts the second count to the "
                        + "two-by-two determinant condition."))), DescribeRole.Theorem),
            Paragraph(Text("For a coordinate projection D(S) with diagonal the indicator of a finite support S, "
                + "Mathlib's diagonal rank and multiplication identities give rank D(S) = |S| and "
                + "D(S)D(T) = D(S ∩ T). Its kernel consists of vectors vanishing on S. In dimension 64, "
                + "S = {0,9,18,27,36,45,54,63} and T = {42} give ranks 8 and 1 with zero product in both orders.")))));
}
