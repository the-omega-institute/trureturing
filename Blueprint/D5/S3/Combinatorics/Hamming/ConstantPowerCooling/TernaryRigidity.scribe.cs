using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class TernaryRigidityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TernaryRigidity.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ternary differences on the Fano plane.",
        H("Common support"),
        Blocks(
            Describe.Lean(DescribeId.Create("ternary-rigidity"),
                DeclarationHandle.Create(Prefix + "ternary_rigidity"),
                H("Rigidity of normalized rows"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume each unequal pair of ternary rows differs by a constant on exactly three positions of total pair weight seven. Two distinct supports would force opposite nonzero differences, so their union would have more than three nonzero entries in the row difference. For any common triple of Fano lines, either the concurrent point or the omitted point cannot have pair weight seven against another row. Hence all rows coincide."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SlopeBalance"))]));
}
