using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class SixAxisAbsolutePairOptimaDocument : IScribeDocumentDefinition
{
    private const string Grouped = "D5/S3/Combinatorics/Polycubes/GroupedRounding/";
    private const string Module = Grouped + "SixAxisAbsolutePairOptima";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At odd radii under the one-exception hypotheses, six-axis pair prices can be expressed using absolute labels.",
        H("Absolute pair prices on six axes"),
        Blocks(
            Describe.Lean(DescribeId.Create("six-axis-absolute-real-optimum"),
                DeclarationHandle.Create(Module + ".root_free_real_optimum"),
                H("Absolute pair prices determine the real optimum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Choose a varying exceptional membership pattern. Every other occupied pattern changes at most twice along the given row listing.")),
                    Paragraph(Text("For every regular pattern, agreement of two rows contributes the group size times the radius on the positive side or minus the group size on the negative side. Disagreement contributes zero. The three pair classes are indexed by whether each row contains the exceptional pattern.")),
                    Paragraph(Text("The absolute exceptional label runs from its group size to that size times the radius. The optimum is the minimum of the flat bound, the two bounds at the label limits, and the average of the two opposing bounds."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("six-axis-absolute-integer-optimum"),
                DeclarationHandle.Create(Module + ".root_free_integer_optimum"),
                H("Both row-cardinality residues determine the grid optimum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a row listing that covers every member of the family, subtract from the ordinary price in each residue the parity correction of each row. The row corrections account for the residue shift introduced by orientation at the first row. Integer clipping then uses the exceptional capacity at the odd radius. Twice the larger of the two clipped integer scores is the grouped optimum."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FourAxisOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OneExceptionOptima"))
        ]));
}
