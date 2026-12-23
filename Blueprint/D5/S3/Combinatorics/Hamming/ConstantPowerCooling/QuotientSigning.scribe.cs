using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class QuotientSigningDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientSigning.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Binary signs on an involution quotient.",
        H("A parity restriction on quotient rows"),
        Blocks(
            Describe.Lean(DescribeId.Create("quotient-signing"),
                DeclarationHandle.Create(Prefix + "quotient_signing"),
                H("Choosing lifts gives a signing"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose one lift of each point and block orbit. If the relative signs at two common point orbits agree, a translate of one block meets the other in two points, contradicting linearity."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quotient-subfamily-parity"),
                DeclarationHandle.Create(Prefix + "quotient_subfamily_parity"),
                H("Odd multiplicities force even pair counts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Restrict the signing to any subfamily in which every used point occurs an odd number of times. The number of unordered row pairs must be even."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity"))]));
}
