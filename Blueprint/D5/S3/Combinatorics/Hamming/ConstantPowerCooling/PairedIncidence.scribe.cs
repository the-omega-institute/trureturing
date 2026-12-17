using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class PairedIncidenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PairedIncidence.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Paired block incidences on five biplane supports.",
        H("From linearity to a bound on retained rows"),
        Blocks(
            Describe.Lean(DescribeId.Create("paired-signs"),
                DeclarationHandle.Create(Prefix + "paired_signs"),
                H("A matching at each incidence forces rectangle signs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Choose a matching for each supported entry in the retained rows. "
                    + "If a rectangle has even parity, a block on the first row and "
                    + "a block on the second share points from two distinct columns. "
                    + "Linearity excludes this even when extra incidences are allowed."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("paired-bound"),
                DeclarationHandle.Create(Prefix + "paired_bound"),
                H("At most 94 block slots under paired incidence containment"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For any of the five explicit supports, retaining 48 or more rows "
                    + "would solve the rectangle equations after at most eight deletions. "
                    + "The deletion theorem therefore leaves at most 47 pairs."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/BiplaneDeletion"))]));
}
