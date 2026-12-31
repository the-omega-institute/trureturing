using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.GraphicalModels;
internal sealed class BinaryPairwiseOddCycleSharpDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "BinaryPairwiseOddCycleSharp", H("Sharp upper gaps on binary pairwise odd cycle graphs"), Blocks(
            Describe.Lean(DescribeId.Create("odd-cycle-independent-support-bound"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseOddCycleSharp.upper_from_no_adjacent"),
                H("Actual cycle support and real table mass bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On the cyclic group of odd order 2q+1, a support with no adjacent ones has at most q vertices, since it is disjoint from its successor shift. In a nonnegative real table with adjacent 11 mass zero every positive-mass assignment obeys this support bound. Summing over all singleton readouts yields the exact real upper inequality on the all-zero cell."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("odd-cycle-exact-integer-marginal-witness"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseOddCycleSharp.oddCycle_all_pair_margins_scaled"),
                H("Literal odd-cycle rotated and three-color witness margins"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The cyclic group ZMod of order 2q+1 carries an actual simple cycle graph. The three-color row table and the integer rotation-row table with q-1 empty rows have exactly q-scaled pair marginal cells on every actual graph edge. The protected categorical marginal is consumed directly; singleton and total identities are proved by explicit finite row-map pushforwards rather than numerical enumeration."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("odd-cycle-all-residue-exact-gap"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseOddCycleSharp.oddCycle_all_residue_gap"),
                H("Odd-cycle exact maxima at every residue scale"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each positive b at most q, at canonical margin scale b on the odd cycle of length 2q+1 the real maximum all-zero mass is b times (q-1) divided by q, and the exact integer maximum is b-1. Both extrema are attained. A surjective longer-to-shorter odd-cycle graph walk fold transports the shorter integer rotation witness, preserving every literal vertex and edge-pair readout. The integer bound follows from the exact real upper inequality and integrality; no semigroup normality premise is needed for this explicit family."))),
                DescribeRole.Theorem)
        )));
}
