using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class TranslationFactorsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TranslationFactors.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Translation factorizations of K7.",
        H("Finite difference classes"),
        Blocks(
            Describe.Lean(DescribeId.Create("translation-factors"),
                DeclarationHandle.Create(Prefix + "tiles_classification"),
                H("Three translation factors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Three translation factors partition the nonzero differences of F7, so their absolute differences are 1, 2 and 3 up to signs. A separate finite witness gives three Hamilton factors covering all edges that cannot be simultaneously relabeled as two translation factors. Thus connected seven-cycles alone do not provide common coordinates."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/AffineCycle"))]));
}
