using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class AffineCycleDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/AffineCycle.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Affine matching cycles.",
        H("Alternating along two matchings"),
        Blocks(
            Describe.Lean(DescribeId.Create("affine-cycle"),
                DeclarationHandle.Create(Prefix + "affine_cycle"),
                H("One alternating fourteen-cycle"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two disjoint affine matchings over F7 have equal slopes and distinct offsets. Alternating one matching forward and the other backward translates the row coordinate by a fixed nonzero amount. The seven translated positions are distinct and the next step returns, giving one alternating fourteen-cycle. Thus a split C6 plus C8 block cannot have simultaneous affine coordinates."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/BlockLines"))]));
}
