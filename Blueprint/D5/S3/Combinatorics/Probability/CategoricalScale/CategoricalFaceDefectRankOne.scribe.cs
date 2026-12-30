using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.CategoricalScale;
internal sealed class CategoricalFaceDefectRankOneDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalFaceDefectRankOne", H("Rank-one actual face period and minor compatibility"), Blocks(
            Paragraph(Text("A rank-one free image and its exact signed residual period impose additional constraints on the original intrinsic determinant panels. Cross multiplication in a genuine integral basis proves divisibility of every literal free column. At one excess forced coordinate, a full panel either uses a free column or consists of all forced columns, whose reduced row map is onto modulo the signed period.")),
            Describe.Lean(DescribeId.Create("rank-one-period-divides-free-entries"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFaceDefectRankOne.rank_one_period_divides_free_entries"),
                H("The rank-one period divides each free entry"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an actual free-coordinate matrix of integral image rank one, its exact positive signed residual period divides every literal entry of each free column. A signed lift at the period and cross multiplication produce signed lifts at the entries of its free image basis; the period property gives their divisibility."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rank-one-exact-cap-period-compatibility"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFaceDefectRankOne.rank_one_exact_cap_period_compatibility"),
                H("One-excess rank-one period compatibility"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the actual free image has rank one, the forced-coordinate count equals the original row rank, and the intrinsic row map is surjective, every positive attained full-minor magnitude is either a multiple of the signed period or coprime to it. In particular the exact maximal determinant cap has this property. The sharp intrinsic construction in the accompanying mathematical result is not asserted as a formalized converse here."))), DescribeRole.Theorem)
        )));
}
