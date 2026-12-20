using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Callan;

internal sealed class LinFuCallanProductStatisticsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted statistics decompose across Callan tree products.",
        H("The weighted count of a graft"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-callan-product-statistics"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Callan/ProductStatistics.attachRight_C_of_rankCuts"),
                H("The weighted count of a graft"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a positive right-permutation factor, graft the two rank-relabeled trees. The global C count at threshold h is the sum of the D count in the corrected factor and the C count in the other factor, at their respective local cut ranks."))),
                DescribeRole.Theorem)),
        []));
}
