using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree;

internal sealed class JohnsonRaviTwentyTwoThreeTransverseProfilesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/TransverseProfiles";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Horizontal profiles at the first transverse pair", H("Horizontal profiles at the first transverse pair"),
        Blocks(
            Claim("aggregate_profiles", "Reduction to the horizontal profile rows",
                "Take a finite index set and three occupancies of size at most 27 for every index. "
                + "Let r be a residue modulo 27 with representative at most 13, and let the prefix size s be one of 7, 9, 11, 13, 15, 17, 19, 21. "
                + "Require the summed occupancy residues to equal r and the summed local horizontal lower bounds to be at most H. "
                + "Writing q for the directional loss and f for the summed spreads, Fits requires q + 1 ≤ min(cyclic distance of r, 9), f ≤ q, H ≤ (s − 1)q, and H + (23 − s)q + 2 ≤ the proposed 23-shift deficit at r. "
                + "Then there is a row (s, r, q, f, low) with low ≤ H. The separate horizontal profiles exclude both s = 19 and s = 21."),
            Claim("transverse_reduction23", "Fiber coordinates for a strict violation",
                "In dimension n ≥ 4 with occupancy below 3^n, a strict violation by 23 shifts leads to a contradiction if the stated continuation excludes every configuration below. "
                + "Complementation when the residue exceeds 13 gives a normalized occupancy C with residue r ≤ 13 and the same cyclic distance. The rank-three bound rules out a greedy 11-pair set P whose shifts all stay in a cube. "
                + "At the first transverse pair, the smaller greedy prefix Q is contained in P. In common coordinates e, the horizontal lift of D maps exactly onto Q, with equal cardinalities. D contains zero and the three cube axes, and the chosen transverse direction z satisfies e z = ((0, 1), 0). "
                + "Every shift in Q scores at least as much as z on C, and every shift outside Q scores at most as much. "
                + "The continuation receives the actual indexed fiber occupancies, an allowed prefix size s, their summed residue r, a summed local horizontal lower bound at most the prefix deficit H, and Fits for s, r, the loss q of z, total spread f, and H. "
                + "Every shift of P has loss plus one at most min(cyclic distance of r, 9). The score of P plus the proposed 23-shift deficit at r is at least 23 times the size of C plus two. These data must imply False."))));

    private static DocumentBlock.Describe Claim(string name, string title, string explanation) =>
        Describe.Lean(DescribeId.Create("johnson-ravi-22-23-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);
}
