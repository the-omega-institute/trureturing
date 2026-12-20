using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class ExecutableInteriorSupportDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A Boolean test and an executable finite family recover literal support at interior maximum labels in columns i with 3 ≤ i and i + 1 < n.",
        H("Executable interior support in the ladder"),
        Blocks(
            Node("ladder-executable-earlier-labels", "earlierLabels", "Earlier labels",
                "The physical labels are ordered by column, with the false rail first in each column.",
                DescribeRole.Definition),
            Node("ladder-executable-earlier-survivors", "earlierSurvivors", "Earlier survivors",
                "Remove the given deletion set from the earlier labels to obtain the candidates for a separate fifth deletion.",
                DescribeRole.Definition),
            Node("ladder-executable-support-test", "supportTest", "Start and candidate test",
                "Accept if the survivor graph has at least two column starts. With exactly one start, accept when the distinguished deletion loses its incoming boundary and the earlier-candidate filter is nonempty. The test uses the circular or Möbius rail matching at the corresponding seam.",
                DescribeRole.Definition),
            Node("ladder-executable-supported-four-bool", "supportedFourBool", "Boolean classifier",
                "Require exactly four distinct vertices, all earlier than the distinguished vertex, before applying the start and candidate test.",
                DescribeRole.Definition),
            Node("ladder-executable-supported-four-correct", "supportedFourBool_eq_true_iff", "Exact classification",
                "For either seam, take a distinguished vertex in column i with 3 ≤ i and i + 1 < n, where n is the ladder width. These bounds supply the width premise 3 ≤ n. The classifier accepts a finite set exactly when it belongs to the literal supported family. Every four-set of earlier labels leaves the distinguished vertex and its full successor column intact. The preceding i columns supply at least 2i earlier vertices, so deleting four leaves at least 2i − 4 ≥ 2 earlier survivors. The interior support criterion reduces the two disconnection tests to column starts and boundary loss, and the local candidate criterion turns the witness condition into nonemptiness of the filter.",
                DescribeRole.Theorem),
            Node("ladder-executable-supported-four-family", "executableSupportedFourSets", "Executable family",
                "Enumerate the four-element subsets of the earlier labels and retain those that pass the start and candidate test.",
                DescribeRole.Definition),
            Node("ladder-executable-supported-four-family-correct", "executableSupportedFourSets_eq", "Equality with the literal family",
                "Under the same bounds and for either seam, the executable and literal families are equal as finite sets of vertex sets. Membership in the enumeration supplies the cardinality and label checks of the classifier, so its exact classification gives both inclusions.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string text, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), role);
}
