using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.Sandpiles;

internal sealed class GaoLiCriticalGroupUpperDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/StatisticalMechanics/Sandpiles/GaoLiCriticalGroupUpper";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/FiniteGroups/gaoli2020sandpileidentity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mass annihilation and column relations yield upper bounds on the critical group order.", H("Critical group order upper bounds"),
        Blocks(
            Describe.Lean(DescribeId.Create("gaolicriticalgroupupper-column-generator"),
                DeclarationHandle.Create(Module + ".columnGenerator"),
                H("columnGenerator"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Mass annihilation and column relations yield upper bounds on the critical group order."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaolicriticalgroupupper-path-weight-positive"),
                DeclarationHandle.Create(Module + ".pathWeight_positive"),
                H("pathWeight positive"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Mass annihilation and column relations yield upper bounds on the critical group order."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaolicriticalgroupupper-path-weight-le-three"),
                DeclarationHandle.Create(Module + ".pathWeight_le_three"),
                H("pathWeight le three"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Mass annihilation and column relations yield upper bounds on the critical group order."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaolicriticalgroupupper-singular-column-multiple-mem-earlier"),
                DeclarationHandle.Create(Module + ".singular_column_multiple_mem_earlier"),
                H("singular column multiple mem earlier"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Mass annihilation and column relations yield upper bounds on the critical group order."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaolicriticalgroupupper-critical-group-card-upper"),
                DeclarationHandle.Create(Module + ".criticalGroup_card_upper"),
                H("criticalGroup card upper"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Mass annihilation and column relations yield upper bounds on the critical group order."))),
                DescribeRole.Theorem))));
}
