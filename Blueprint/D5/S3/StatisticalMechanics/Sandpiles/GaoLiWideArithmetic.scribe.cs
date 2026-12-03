using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.Sandpiles;

internal sealed class GaoLiWideArithmeticDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideArithmetic";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/FiniteGroups/gaoli2020sandpileidentity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Order inequalities for wide grids of length at least sixteen.", H("Order comparisons for wide grids"),
        Blocks(
            Describe.Lean(DescribeId.Create("gaoliwidearithmetic-wide-mass-bounds"),
                DeclarationHandle.Create(Module + ".wide_mass_bounds"),
                H("wide mass bounds"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Order inequalities for wide grids of length at least sixteen."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaoliwidearithmetic-wide-order-comparison"),
                DeclarationHandle.Create(Module + ".wide_order_comparison"),
                H("wide order comparison"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Order inequalities for wide grids of length at least sixteen."))),
                DescribeRole.Theorem))));
}
