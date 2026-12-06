using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Entropy.CsirmazIngleton;

internal sealed class FiniteLawDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Entropy/CsirmazIngleton/FiniteLaw";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A conditional product realizes the indexed copies for every finite law.",
        H("The finite-law Csirmaz inequality"),
        Blocks(
            Paragraph(Text("The law keeps the xyab and xycd marginals. At depth i+j its conditioning block holds i+1 copies of a and j copies of b. Factor permutations establish the two child transports and the root equality. The prefix defect is bounded by (i+1)A+jB, so the recurrence has cost T+(2i+3)A+(2j+1)B.")),
            Describe.Lean(
                DescribeId.Create("original"),
                DeclarationHandle.Create(Module + ".Original"),
                H("The six labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The constructors label x, y, a, b, c and d."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("journal-four"),
                DeclarationHandle.Create(Module + ".journalFour"),
                H("The exact journal row"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Write T for the sum of the two Ingleton expressions, A and B for the defects of a and b, and U for the primary CMI given a. The row uses S=T+B and q=2^k-1, and asserts qS+((k+1)2^k-1)A+(k-1)qB+U is nonnegative."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("journal-four-finite"),
                DeclarationHandle.Create(Module + ".journal_four_finite"),
                H("Journal equation (4) for finite laws"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A normalized nonnegative mass and six finite readouts give the exact row in nats. Injective tagging makes a common finite alphabet available without changing any marginal entropy.")))))));
}
