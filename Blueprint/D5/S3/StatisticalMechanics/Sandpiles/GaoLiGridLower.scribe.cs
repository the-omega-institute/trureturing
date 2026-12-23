using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.Sandpiles;

internal sealed class GaoLiGridLowerDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/StatisticalMechanics/Sandpiles/GaoLiGridLower";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/FiniteGroups/gaoli2020sandpileidentity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Independent earlier-parent choices bound the corner critical group order from below.", H("Critical group order lower bounds on grids"),
        Blocks(
            Describe.Lean(DescribeId.Create("gaoligridlower-column-major"),
                DeclarationHandle.Create(Module + ".columnMajor"),
                H("columnMajor"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Independent earlier-parent choices bound the corner critical group order from below."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaoligridlower-column-major-lt"),
                DeclarationHandle.Create(Module + ".columnMajor_lt"),
                H("columnMajor lt"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Independent earlier-parent choices bound the corner critical group order from below."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaoligridlower-earlier-neighbors"),
                DeclarationHandle.Create(Module + ".earlierNeighbors"),
                H("earlierNeighbors"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Independent earlier-parent choices bound the corner critical group order from below."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaoligridlower-mem-earlier-neighbors"),
                DeclarationHandle.Create(Module + ".mem_earlierNeighbors"),
                H("mem earlierNeighbors"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Independent earlier-parent choices bound the corner critical group order from below."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaoligridlower-corner-det-lower"),
                DeclarationHandle.Create(Module + ".corner_det_lower"),
                H("corner det lower"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Independent earlier-parent choices bound the corner critical group order from below."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaoligridlower-critical-group-card-eq-det"),
                DeclarationHandle.Create(Module + ".criticalGroup_card_eq_det"),
                H("criticalGroup card eq det"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Independent earlier-parent choices bound the corner critical group order from below."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaoligridlower-critical-group-card-lower"),
                DeclarationHandle.Create(Module + ".criticalGroup_card_lower"),
                H("criticalGroup card lower"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Independent earlier-parent choices bound the corner critical group order from below."))),
                DescribeRole.Theorem))));
}
