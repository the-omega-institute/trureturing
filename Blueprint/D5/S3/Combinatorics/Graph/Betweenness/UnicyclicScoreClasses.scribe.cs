using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness;

internal sealed class UnicyclicScoreClassesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Native geodesic betweenness and degree classes.",
        H("Native geodesic betweenness and degree classes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mem-geodesics"), DeclarationHandle.Create(Owner + "mem_geodesics"),
                H("mem geodesics"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper), Blocks(Paragraph(Text("Membership means a walk has length equal to the graph distance."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("geodesics-card-pos"), DeclarationHandle.Create(Owner + "geodesics_card_pos"),
                H("geodesics card pos"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper), Blocks(Paragraph(Text("Connectedness supplies a shortest walk between every two endpoints."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("path-fraction"), DeclarationHandle.Create(Owner + "pathFraction"),
                H("pathFraction"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper), Blocks(Paragraph(Text("The number of shortest walks through the evaluated vertex divided by the total number of shortest walks."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("betweenness"), DeclarationHandle.Create(Owner + "betweenness"),
                H("betweenness"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper), Blocks(Paragraph(Text("The rational sum over distinct unordered endpoints excluding the evaluated vertex."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("path-fraction-swap"), DeclarationHandle.Create(Owner + "pathFraction_swap"),
                H("pathFraction swap"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper), Blocks(Paragraph(Text("Reversing shortest walks preserves the fraction through the evaluated vertex."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pair-weight-nonneg"), DeclarationHandle.Create(Owner + "pairWeight_nonneg"),
                H("pairWeight nonneg"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper), Blocks(Paragraph(Text("Each guarded endpoint contribution to betweenness is nonnegative."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pair-weight-eq-zero-of-avoids"), DeclarationHandle.Create(Owner + "pairWeight_eq_zero_of_avoids"),
                H("pairWeight eq zero of avoids"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper), Blocks(Paragraph(Text("When every geodesic avoids the evaluated vertex the endpoint contribution vanishes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("betweenness-eq-sum-pair-weight"), DeclarationHandle.Create(Owner + "betweenness_eq_sum_pairWeight"),
                H("betweenness eq sum pairWeight"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper), Blocks(Paragraph(Text("The guarded weights sum over ordered representatives of unordered endpoint pairs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("active-root-iff-degree-ge-three"), DeclarationHandle.Create(Owner + "active_root_iff_degree_ge_three"),
                H("active root iff degree ge three"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper), Blocks(Paragraph(Text("A cycle root has a nonempty off-cycle attachment exactly when it is a hub."))),
                DescribeRole.Theorem)),
        []));
}
