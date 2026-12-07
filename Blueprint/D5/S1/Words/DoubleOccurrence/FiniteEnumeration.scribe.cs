using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.DoubleOccurrence;

internal sealed class FiniteEnumerationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/DoubleOccurrence/FiniteEnumeration.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Recursive typed mate enumeration is exhaustive and has no duplicates.",
        H("Enumerating the Typed Mate Maps"),
        Blocks(
            Describe.Lean(DescribeId.Create("the-enumeration-is-complete"),
                DeclarationHandle.Create(Prefix + "mem_enumerate"), H("The enumeration is complete"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Pair the first slot with each possible partner. Choose singleton, long repeat or long return, then continue with the remaining slots in order."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("the-enumeration-has-no-duplicates"),
                DeclarationHandle.Create(Prefix + "enumerate_nodup"), H("The enumeration has no duplicates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The partner and type at the first slot determine the first branch, and the restriction to the complement determines the recursive choice."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("the-finite-predicate-agrees-with-the-boundary-test"),
                DeclarationHandle.Create(Prefix + "accepted_iff"), H("The finite predicate agrees with the boundary test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The executable test counts joined boundaries directly after removing a pair and keeping the order of the other slots."))), DescribeRole.Theorem))));
}
