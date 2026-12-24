using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class SixRowProfileDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowProfile.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The multiplicity profile of six rows.",
        H("Odd point multiplicities in a biplane"),
        Blocks(
            Describe.Lean(DescribeId.Create("six-row-profile"),
                DeclarationHandle.Create(Prefix + "six_row_profile"),
                H("Ten unused points and ten triple points"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Select six rows in a symmetric 2-(56,11,2) design so that each used point occurs an odd number of times. Two points of multiplicity five would share at least four rows. The first two moments force the number of such points to be divisible by three, so none occur. Exactly ten points are unused, 36 occur once and ten occur three times."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientColumns"))]));
}
