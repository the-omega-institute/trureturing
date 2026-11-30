using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class CyclicStackedPeriodicDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedPeriodic";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Categorical covers of cyclic stacked three-manifolds with period divisible by four",
        H("Categorical covers of cyclic stacked three-manifolds with period divisible by four"),
        Blocks(Describe.Lean(
            DescribeId.Create("cyclic-stacked-periodic-depth-two"),
            DeclarationHandle.Create($"{Module}.cyclic_stacked_two_cover"),
            H("The prescribed relative cone has a two-cover at depth two"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "Fold the graph of short edges onto the cycle of even vertices. "
                + "Alternating singleton and triple carriers make both embedded relative cones categorical. "
                + "The complementary faces move to the even cycle by rows read from their crossing edges and consecutive triangles."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cyclic-stacked-periodic-exact-category"),
                DeclarationHandle.Create($"{Module}.cyclic_stacked_weak_one_and_stable_two"),
                H("Weak category is one and stable category is two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
                Blocks(Paragraph(Text(
                    "The order complex is contractible. The finite two-cover and the all-depth lower bound "
                    + "give stable category two for every cycle length greater than eight and divisible by four."))),
                DescribeRole.Theorem))));
}
