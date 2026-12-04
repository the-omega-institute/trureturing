using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven;

internal sealed class JohnsonRaviTwentyFourToTwentySevenFiberOccupancyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Basis-direction loss controls ternary fiber occupancy", H("Basis-direction loss controls ternary fiber occupancy"),
        Blocks(
            Claim("rankFour_fiber_occupancy", "Minority occupancy in each rank-four fiber",
                "In coordinates on the span of the independent shifts, a fiber contributes one loss per standard axis. Split the grid into three slices along the last axis. Earlier losses add over the slices, while the last loss is at least the spread of their occupancies. The rank-four profile forces at least 30 losses when the minority occupancy is between 28 and 40."),
            Claim("rankFive_rounding_error", "Error in majority rounding of rank-five fibers",
                "Apply the same slice recurrence one rank higher. Below 58 losses, the fiber loss is at least twice the minority occupancy. The chosen shifts preserve the fibers, so the losses add across them. A total loss budget of 42 changes at most 21 points when rounding to full cosets."),
            Claim("rankFour_rounding_error", "Error in majority rounding of rank-four fibers",
                "With at most 20 basis losses, the rank-four occupancy profile charges at least twice the minority count in each fiber. The sum of the minority counts is the number of changed sites, which is at most ten."),
            Claim("rankFour_majority_rounding", "Six one-sided edits at residue six or 75",
                "The rounded size is a multiple of 81. Since rounding changes at most ten points, the two edit counts differ by six, with the direction fixed by the residue. The rank-four profile bounds the combined loss of the deletion and insertion counts by 20. If both counts were positive, their profile values would exceed 20."),
            Claim("rankFour_majority_rounding_le_basis_loss", "Rounding error bounded by four basis losses",
                "For a finite set B in the ternary grid and four linearly independent shifts, let H be their span and C the majority rounding of B on the H-cosets. The span has 81 points, and 81 divides the size of C. Each fiber has minority occupancy between zero and 40. Complementation preserves the directional losses, so the checked rank-four profile evaluated at the minority occupancy bounds the fiber loss from below. The profile is at least the minority occupancy throughout this range. Summing over the fibers bounds the symmetric difference of B and C by the sum of the four directional losses."),
            Claim("rankFour_majority_rounding_edit_cap", "Majority edit sizes at residue distances thirteen through fifteen",
                "Let q be the distance of |B| from a multiple of 81, with 13≤q≤15. If the four independent shifts have total directional loss at most 4(q−1), each of the two edit sets from majority rounding has size at most 21, 24 or 28 at q=13, q=14 or q=15, respectively. "
                + "The total edit count is at most 56. In each fiber only one edit sign occurs, and its size is the minority occupancy. The rank-four profile is subadditive for arguments whose sum is at most 56. Summing separately by sign therefore bounds the sum of the two global profile values by the loss budget. "
                + "If x≥y are the two edit counts, the divisibility of the rounded size by 81 and the total edit bound give x=y+q. A finite kernel check of the total and profile bounds for these sizes gives the three bounds on x."),
            Claim("rankFour_majority_rounding_sixteen_to_seventeen", "Majority edit sizes at residue distances sixteen and seventeen",
                "Let r be |B| mod 81 and q=min(r,81−r) in {16,17}. Suppose four independent shifts have total directional loss at most 4(q−1). Write x and y for the larger and smaller edit sizes from majority rounding on cosets of their span. Then x=y+q. Deletions exceed insertions by q at r=q, and insertions exceed deletions by q at r=81−q. "
                + "Use the minimum sum of original profile values over partitions into minority sizes at most 40. The refined profile agrees with the original through 40 and is subadditive through total 64. Applying it separately to the two signs bounds the sum of the resulting profile values by 4(q−1). The total edit size is at most the same budget. "
                + "The signed difference between deletions and insertions is congruent to r modulo 81 because the rounded size is divisible by 81. Its magnitude could be 81−q only for q=17 with (x,y)=(64,0), which costs 65 against the budget of 64. With magnitude q, the congruence fixes the sign. "
                + "The two arithmetic budget inequalities hold exactly for y=0,…,14 at q=16 and y∈{0,…,16,18} at q=17, with x=y+q. At q=17, the pair (34,17) costs 65. These ranges describe the arithmetic constraints on geometric edits."),
            Claim("rankFour_edit_fiber_profile", "Separate local profiles for the two signs of majority edits",
                "Given B and four linearly independent directions, round each coset of their span to its majority. In each fiber with minority occupancy m, the deletion and insertion sizes are (m,0) or (0,m), and their sum is at most 40. The sum of the two local profile values is at most the original fiber’s total loss along the four basis directions. Summing gives the aggregate profile bound by the total basis loss of B. The wrapped-case proof in rankFour_low_shift_loss uses the fiber cap and the aggregate profile bound."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string proof) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-24-27-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);
}
