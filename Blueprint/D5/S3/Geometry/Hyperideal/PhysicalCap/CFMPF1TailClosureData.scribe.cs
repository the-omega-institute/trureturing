using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPF1TailClosureDataDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual packed compulsory closure and minimal seed tables", H("Actual packed compulsory closure and minimal seed tables"), Blocks(
            Describe.Lean(DescribeId.Create("actual-minimal-seed-tables"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPF1TailClosureData.actual_minimal_seed_tables"),
                H("Exact incoming-only seeded closure tables"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual rooted count enumerator uses a checked two-bit root-count word and an occupied-cell word, adds each forced flat cell once, and recursively closes allowed double-wide fragments. The two literal incoming-only seed enumerations produce the displayed exact variant code lists, with 29 and 12 distinct keys respectively. This is the finite count model, not a native geometric termination theorem."))), DescribeRole.Theorem))));
}
