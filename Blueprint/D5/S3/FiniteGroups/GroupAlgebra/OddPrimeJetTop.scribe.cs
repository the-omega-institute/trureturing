using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GroupAlgebra;

internal sealed class OddPrimeJetTopDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The nonidentity Frobenius summands in the actual original kernel.", H("Actual off-diagonal top maps"), Blocks(
            Describe.Lean(DescribeId.Create("odd-prime-jet-top-cardinality"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/GroupAlgebra/OddPrimeJetTop.offDiagonalTop_cardinality"),
                H("An actual subgroup of order p^(n(n−1))"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let p be any odd prime, n at least one, and K any finite field in any universe of order p^n with its given F=ZMod p algebra structure. Write Phi(x)=x^p. Every unrestricted F-linear endomorphism has unique linearized coordinates sum_(i<n) a_i Phi^i. The coordinate supplier is the attributed upstream CFSG adaptation in FiniteJetCoefficients. Define W0 by a_0=0, equivalently the direct sum of K Phi^i for 1≤i<n. This condition is neither the vanishing of the ordinary trace nor the condition T(1)=0.")),
                    Paragraph(Text("For every normalized q, the map T↦(1+top(T),identity original label) embeds the additive group of all top maps into the actual kernel of the label projection. Products of two top operators vanish, so multiplication of these units adds T. Uniqueness of the actual commutant coordinates proves injectivity. Restricting the embedding to W0 gives a subgroup with exactly n−1 free K coordinates, hence order p^(n(n−1)). For n=1 it is trivial. This count alone makes no assertion that this subgroup is the commutator subgroup."))), DescribeRole.Theorem)))));
}
