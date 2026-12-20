using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class TenOddEquivalenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenOddEquivalence.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ten-point witnesses and odd multiplicities.",
        H("Recognizing the six rows"),
        Blocks(
            Describe.Lean(DescribeId.Create("ten-implies-odd"),
                DeclarationHandle.Create(Prefix + "ten_implies_odd"),
                H("The pair intersection bound forces odd multiplicities"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When two distinct rows meet in at most two points, every pair of witness rows already shares its two prescribed points. Each named point therefore occurs three times among the six rows. Every other used point occurs once."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ten-iff-odd"),
                DeclarationHandle.Create(Prefix + "ten_iff_odd"),
                H("Equivalence for a biplane"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a symmetric 2-(56,11,2) design a ten-point witness exists exactly when some six rows use every point in their union an odd number of times."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddTenWitness"))]));
}
