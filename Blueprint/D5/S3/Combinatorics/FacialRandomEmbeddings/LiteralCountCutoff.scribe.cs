using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class LiteralCountCutoffDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact single-cutoff physical reconstruction",
        H("Exact single-cutoff physical reconstruction"), Blocks(
            Describe.Lean(DescribeId.Create("explicit-finite-minimax-breakpoint"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCountCutoff.explicit_minimax"),
                H("Exact finite minimax with an explicit shared tie mixture"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The weighted breakpoint balances the two losses exactly. All entries strictly above the pivot use one conditional law and those below use the other. A common rational fraction handles ties."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-informative-count-support"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCountCutoff.informative_count_bounds"),
                H("Physical-only tail rows have zero conditional distance"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The protected collision-free count ceiling constrains every positive-distance row. The original physical row itself is used as fallback when the collision-free fibre is empty."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-cutoff-primal-dual"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCountCutoff.literal_one_cutoff_decoder"),
                H("The original word model has an attained exact one-cutoff minimax decoder"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit breakpoint equals the normalized actual count likelihood threshold. On informative counts it strictly decreases, so the mixture is ordered and only one distinct count can require fractional mixing. The row law is normalized, nonnegative, and supported on the actual count fibre. The exact balanced risk equals its dual certificate and beats or ties every competing common count decoder."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-cutoff-full-information-gain"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCountCutoff.literal_cutoff_full_information"),
                H("One-cutoff count decoder beats blind mixing without losing full-mask minimax power"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same attained decoder is strictly better than blind half-distance for every allowed excess at least two. The exact full-mask dual value equals the count dual value, so no competing full cap-mask decoder has smaller worst conditional reconstruction risk."))), DescribeRole.Theorem))));
}
