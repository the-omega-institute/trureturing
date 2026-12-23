using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingCutsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCuts.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equal Pauli marginals determine three sharp bounds on the distribution of the XOR label.",
        H("Sharp cuts for the four Pauli labels"),
        Blocks(
            Describe.Lean(DescribeId.Create("joint-law"), DeclarationHandle.Create(Prefix + "IsCoupling"),
                H("Joint law with equal marginals and prescribed XOR law"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A joint table is nonnegative. Its row and column sums both give p, and "
                    + "summing all entries with label XOR equal to k gives q at k."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("three-cuts"), DeclarationHandle.Create(Prefix + "exists_coupling_iff"),
                H("The three cut inequalities are necessary and sufficient"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let p and q be real probability distributions on the four labels 0, X, Y, Z. "
                    + "A joint law with both marginals p and XOR law q exists exactly when "
                    + "1 − q₀ − qₖ ≤ 2 min(p₀ + pₖ, 1 − p₀ − pₖ) for every k other than 0. "
                    + "The left side is the crossing probability for the cut containing 0 and k. "
                    + "For the reverse implication, split half the mass of each nonzero difference "
                    + "between its two complementary edges. Explicit bounds on the first split, "
                    + "then the difference and sum of the remaining two splits, give a symmetric "
                    + "table. The unused weight at each vertex goes on the diagonal."))),
                DescribeRole.Theorem)),
        []));
}
