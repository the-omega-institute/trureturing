using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.CategoricalScale;
internal sealed class CategoricalFareySmallTerminalArithmeticDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalFareySmallTerminalArithmetic", H("Exact normalized terminal heights for determinant caps eight to thirty-five"), Blocks(
            Paragraph(Text("This finite arithmetic certificate completes the small terminal height estimates in Universal positive-box Farey scale spectrum at every determinant (DAG_FAREY_ALL_DETERMINANTS.md, blob 5a48496dbececf53f9d1f0daf1c8c3c75aba1575). The actual smallThreshold and smallDenCap functions are imported from the native small scale producer. For every possible dimension at these caps and every admissible pair of positive integer normalized gcd and maximum denominator, the dependent finite index bounds check the exact three conductor estimates using ordinary kernel reduction. The actual dimension bound and product bound instantiate those certificates, including the improved divided-row half cap and the dimension-two cap-eight exception.")),
            Describe.Lean(DescribeId.Create("small-terminal-arithmetic"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallTerminalArithmetic.small_terminal_arithmetic"),
                H("Every actual small normalized height lies below its finite group threshold"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite certificates quantify only over actual allowed dimensions and product-bounded positive gcd and maximum-denominator pairs. For any scale at least the verified small threshold, the gcd-one improved coin bound, reflected even bound and larger-gcd bound follow in the original integer inequalities. No arbitrary geometric simplex or target is enumerated or assumed."))), DescribeRole.Theorem)
        )));
}
