using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.NormalSubgroupOrders;

internal sealed class MinimalNonnilpotentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite minimal nonnilpotent group has a proper nontrivial normal subgroup.",
        H("Normal Subgroups in Minimal Nonnilpotent Groups"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exists-proper-normal-of-minimal-nonnilpotent"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/MinimalNonnilpotent.exists_proper_normal_of_minimal_nonnilpotent"),
                H("Existence of a proper normal subgroup"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If two distinct maximal subgroups have nontrivial intersection, choose an intersection of largest order. The normalizer condition inside each maximal subgroup forces its global normalizer to be the whole group. If all distinct maximal subgroups meet trivially, counting the nonidentity elements in each conjugacy orbit rules out the case where all maximal subgroups normalize only themselves."))),
                DescribeRole.Theorem))));
}
