using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Solenoid;

internal sealed class DyadicDoublingEntropyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Doubling on the existing dyadic solenoid has topological cover entropy log two.",
        H("Entropy of Dyadic Solenoid Doubling"),
        Blocks(
            Paragraph(Text(
                "Let S be the existing DyadicSolenoid: compatible sequences in the unit additive circle with 2 x(n+1)=x(n), "
                + "with its product-subspace topology and inherited uniformity. Set D(x)=2 x. "
                + "The entropy below is Mathlib's Dynamics.coverEntropy, defined by the exponential growth of minimal finite Bowen-Dinaburg covers over uniform entourages, in EReal.")),
            Describe.Lean(
                DescribeId.Create("dyadic-solenoid-doubling-entropy"),
                DeclarationHandle.Create("D5/S1/Solenoid/DyadicDoublingEntropy.dyadic_doubling_entropy"),
                H("The exact entropy of doubling"),
                StatementSource.FromAuthor(Disp(new Formula.Relation(
                    new Formula.FunctionCall(FormulaIdentifier.Create("coverEntropy"), [F.Id("D"), F.Id("S")]),
                    FormulaRelationOperator.Equal,
                    new Formula.FunctionCall(FormulaIdentifier.Create("log"), [D(2)])))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The equality is coverEntropy D univ = log 2, with natural logarithm and no additional assumptions. "
                        + "For circle doubling, the subgroup of points killed by 2^n has 2^n elements. A nonzero difference killed by 2^n "
                        + "reaches the half-period point during its first n iterates: either doubling already kills it, or induction applies to its double. "
                        + "Thus the orbit balls of radius 1/8 centered at these points are pairwise disjoint. Mathlib's dynamical-net cardinality and entropy comparison give the lower bound.")),
                    Paragraph(Text(
                        "For the upper bound, fix a positive circle scale, choose M with 1/M smaller than that scale, and use the uniform grid of denominator M times 2^n. "
                        + "Taking the integer part of M times 2^n times a representative in [0,1) gives a grid point within 1/(M times 2^n). "
                        + "At time k<n the distance is at most 2^k times the initial distance, so the grid spans every length-n orbit. "
                        + "Its cardinality is at most M times 2^n. The fixed factor M contributes zero exponential growth, giving the upper bound log 2 for every circle entourage and every subset.")),
                    Paragraph(Text(
                        "For the solenoid, write pi_N for coordinate N. Compatibility gives pi_j = multiplication by 2^(N-j) after pi_N when j<=N. "
                        + "Consequently the pullbacks of the circle uniformity form a decreasing directed family whose infimum is exactly the inherited solenoid uniformity. "
                        + "Every solenoid entourage contains a pullback from one coordinate. Choose this coordinate and then a symmetric smaller circle entourage before varying n. "
                        + "Mathlib's semiconjugacy covering estimate transfers the circle upper bound. Coordinate zero is uniformly continuous and surjective, "
                        + "with lifts supplied by the existing realFlow, so its factor inequality transfers the lower bound.")),
                    Paragraph(Text(
                        "This is the classical entropy computation for the natural extension of circle doubling, proved here on the displayed additive carrier. "
                        + "The relation combines finite-time orbit counting with the cofinal family of all coordinate pullbacks. "
                        + "No single coordinate supplies the full solenoid uniformity, and the coordinate chosen for an entourage is fixed independently of the orbit length. "
                        + "The formal statement concerns doubling on this carrier; broader inverse-limit entropy assertions require their own hypotheses and proofs."))),
                DescribeRole.Theorem))));
}
