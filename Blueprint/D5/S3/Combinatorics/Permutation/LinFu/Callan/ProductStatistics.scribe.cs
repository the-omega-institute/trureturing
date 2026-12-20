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
                Blocks(Paragraph(Text("Relabel the two factor trees along their sorted label lists and graft them to obtain T. If the retained factor has positive size and h is at most the first leaf label of T, the global C count at h equals the D count of the retained factor at the number of its nonroot labels below h, plus the C count of the detached factor at the number of its labels at most the last retained label."))),
                DescribeRole.Theorem)),
        []));
}
