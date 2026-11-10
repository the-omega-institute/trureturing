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
                    Paragraph(Text("For every normalized q, the map T↦(1+top(T),identity original label) embeds the additive group of all top maps into the actual kernel of the label projection. Products of two top operators vanish, so multiplication of these units adds T. Uniqueness of the actual commutant coordinates proves injectivity. Restricting the embedding to W0 gives a subgroup with exactly n−1 free K coordinates, hence order p^(n(n−1)). For n=1 it is trivial. This count alone makes no assertion that this subgroup is the commutator subgroup."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("odd-prime-jet-top-scalar-difference"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/GroupAlgebra/OddPrimeJetTop.scalar_difference_mem"),
                H("The scalar-action image lies in W0"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Conjugating T by constant field scalar a sends its i-th linearized coefficient to a^(1−p^i) times that coefficient. At i=0 this factor is one. Thus every difference a T a^(-1)−T lies in W0."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("odd-prime-jet-top-scalar-image"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/GroupAlgebra/OddPrimeJetTop.offDiagonal_scalar_difference"),
                H("Every W0 map is a scalar-action difference"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("One scalar a works for all maps in W0: every T in W0 can be written as a S a^(-1)−S. Choose a generator of K's multiplicative group. For 1≤i<n, the positive integer p^i−1 is smaller than p^n−1, so a^(p^i−1) is not one. Therefore a^(1−p^i)−1 is nonzero. Divide the i-th coefficient of T by that factor to construct S, and set its identity coefficient to zero. The unique linearized-coordinate equivalence proves equality as actual F-linear maps. This is the scalar-action image computation; identifying the actual group commutator subgroup requires the corresponding operator group argument."))), DescribeRole.Theorem)))));
}
