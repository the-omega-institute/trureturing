using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class SevenAxisCutoffFiveRefutationDocument : IScribeDocumentDefinition
{
    private const string Grouped = "D5/S3/Combinatorics/Polycubes/GroupedRounding/";
    private const string Module = Grouped + "SevenAxisCutoffFiveRefutation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every uniform physical cutoff for seven bilateral axes is at least six.",
        H("A seven-axis failure from radius five to radius nine"),
        Blocks(
            Describe.Lean(DescribeId.Create("seven-axis-cutoff-five-refutation"),
                DeclarationHandle.Create(Module + ".refutes_cutoff_through_five"),
                H("No seven-axis physical cutoff is at most five"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take weights (10, 7, 3, 3, 3, 1, 1) and quota 19. The inclusion-minimal winning rows have masks 7, 11, 29, 19, and 99 in that order. They all require axis zero. Axis two is the exceptional pattern, with three changes along the row listing, while each other pattern changes at most twice.")),
                    Paragraph(Text("The new required axis contributes its label to every row. With that label at radius r, the two optima each increase by r from the corresponding six-axis values. At radius five the real and grid optima are 5 and 3. At radius nine both attain 9. The floor gap changes from one to zero, so the finite-window criterion excludes a cutoff at most five."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FiniteOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FourAxisOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OddRadiusOneExceptionEventual")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "RealAxisScores"))
        ]));
}
