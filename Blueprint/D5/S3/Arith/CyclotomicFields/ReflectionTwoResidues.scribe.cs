using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class ReflectionTwoResiduesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two residue rows for the first-layer golden unit norm",
        H("Two residue rows for the first-layer golden unit norm"), Blocks(
            Describe.Lean(DescribeId.Create("golden-reflection-two-residue-criterion"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionTwoResidues.twoRowCriterion"),
                H("The two residue rows give a constructive span decision"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Given the descended actual global unit coordinates, the criterion uses a nonzero pure-golden column or a nonzero two-column minor. The field descent is a separate written argument."))), DescribeRole.Theorem))));
}
