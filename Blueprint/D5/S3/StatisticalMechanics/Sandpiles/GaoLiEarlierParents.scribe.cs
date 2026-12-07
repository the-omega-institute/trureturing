using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.Sandpiles;

internal sealed class GaoLiEarlierParentsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/StatisticalMechanics/Sandpiles/GaoLiEarlierParents";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/FiniteGroups/gaoli2020sandpileidentity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Earlier-parent assignments inject into rooted forests.", H("Earlier-parent rooted forests"),
        Blocks(
            Describe.Lean(DescribeId.Create("gaoliearlierparents-forest-graph"),
                DeclarationHandle.Create(Module + ".forestGraph"),
                H("forestGraph"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Earlier-parent assignments inject into rooted forests."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaoliearlierparents-rooted-forest"),
                DeclarationHandle.Create(Module + ".RootedForest"),
                H("RootedForest"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Earlier-parent assignments inject into rooted forests."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaoliearlierparents-rooted-forest-card"),
                DeclarationHandle.Create(Module + ".rootedForest_card"),
                H("rootedForest card"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Earlier-parent assignments inject into rooted forests."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaoliearlierparents-earlier-assignment"),
                DeclarationHandle.Create(Module + ".EarlierAssignment"),
                H("EarlierAssignment"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Earlier-parent assignments inject into rooted forests."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaoliearlierparents-assignment-edges"),
                DeclarationHandle.Create(Module + ".assignmentEdges"),
                H("assignmentEdges"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Earlier-parent assignments inject into rooted forests."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaoliearlierparents-assignment-edges-le"),
                DeclarationHandle.Create(Module + ".assignmentEdges_le"),
                H("assignmentEdges le"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Earlier-parent assignments inject into rooted forests."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaoliearlierparents-assignment-forest"),
                DeclarationHandle.Create(Module + ".assignmentForest"),
                H("assignmentForest"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Earlier-parent assignments inject into rooted forests."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaoliearlierparents-assignment-forest-injective"),
                DeclarationHandle.Create(Module + ".assignmentForest_injective"),
                H("assignmentForest injective"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Earlier-parent assignments inject into rooted forests."))),
                DescribeRole.Theorem))));
}
