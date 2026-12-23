using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class CyclicExclusionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicExclusion.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four incompatible cyclic rows.",
        H("Excluding a triangle"),
        Blocks(
            Describe.Lean(DescribeId.Create("cyclic-exclusion"),
                DeclarationHandle.Create(Prefix + "four_row_obstruction"),
                H("The normalized four-row obstruction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The base row fixes the first family of differences. Generate all three remaining families by complementary residues. Pack dot products into separate blocks of 56 bits. A bound on each product sum rules out carries between blocks, and folding at 28 bits marks every compatible pair. Bisect the marked positions and check that each possible edge between the first two families has no common neighbor in the third. The kernel verifies all six step orders."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicCandidates"))]));
}
