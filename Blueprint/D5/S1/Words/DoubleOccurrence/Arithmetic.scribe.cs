using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.DoubleOccurrence;

internal sealed class ArithmeticDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/DoubleOccurrence/Arithmetic.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The explicit binomial sum equals the conjectured cubic at every size at least three.",
        H("Evaluating the Grouped Count"),
        Blocks(
            Describe.Lean(DescribeId.Create("the-cubic-for-all-sizes-at-least-three"),
                DeclarationHandle.Create(Prefix + "explicitCount_formula"), H("The cubic for all sizes at least three"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Evaluate the cases n equals 3 and 4 directly. For n equals k plus 5, Pascal's rule reduces the weighted rows to 140 plus 144k plus 72 times the binomial coefficient k choose 2 plus 14 times k choose 3. The binomial polynomial identities give the cubic."))), DescribeRole.Theorem))));
}
