using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.DoubleOccurrence;

internal sealed class SizeEquivalenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/DoubleOccurrence/SizeEquivalence.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Typed templates and length allocations classify the words at fixed size.",
        H("Classification at Fixed Size"),
        Blocks(
            Describe.Lean(DescribeId.Create("the-fixed-size-equivalence"),
                DeclarationHandle.Create(Prefix + "sizeWordEquiv"), H("The fixed-size equivalence"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose an accepted typed template with two, three or four mate pairs and allocate its lengths to total size n. Expansion is a bijection onto the qualifying leximin words."))), DescribeRole.Definition))));
}
