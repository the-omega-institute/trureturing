using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming;

internal sealed class PermutationOneErrorDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Hamming/PermutationOneError.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum number of distinct radius-one reports of a finite permutation family equals its size minus a maximum matching in the distance-two graph. It also equals that graph's independence number.",
        H("One-Error Reports of Permutations"),
        Blocks(
            Describe.Lean(DescribeId.Create("permutation-one-error-distance-two"),
                DeclarationHandle.Create(Owner + "distanceTwo"), H("Distance-two graph"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The vertices are the permutations in the finite family. Two permutations are adjacent when they differ at exactly two positions."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("permutation-one-error-report"),
                DeclarationHandle.Create(Owner + "IsReport"), H("Admissible reports"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose one function on the carrier for each permutation. This function may disagree with its permutation at at most one position."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("permutation-one-error-sharp"),
                DeclarationHandle.Create(Owner + "sharp_report_count"), H("Exact minimum and its matching certificate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Two distinct permutations can share a report exactly when they are adjacent. The triangle inequality and the two-position minimum for distinct permutations give necessity. Changing one of the two disagreements gives a common report. Since such permutations differ by a transposition, the graph has a bipartition by sign.")),
                    Paragraph(Text("A maximum Hall deficiency gives an independent set and a matching whose sizes sum to at least the family size. Independent sets require distinct reports. Each matched edge can share one report, with every unmatched permutation reporting itself. These lower and upper counts meet, so the matching, the independent set and the report family all attain the respective optima.")),
                    Paragraph(Text("An independent set here is a subfamily whose distinct permutations differ in at least three positions. The result includes an empty family and an empty carrier."))),
                DescribeRole.Theorem))));
}
