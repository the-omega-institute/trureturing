using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class WeiWeiBlockSignSeriesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/weiwei2026oddzeta");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict comparison and rational cotangent evaluation for the odd residue weights.",
        H("Block signs and bilateral residue weights"),
        Blocks(
            Node("OddResidue", "Odd residue classes", DescribeRole.Definition,
                "For every natural M, OddResidue M is the subtype of a in ZMod (4M) with Odd (ZMod.val a). "
                + "For M > 0, ZMod.val a is the least nonnegative representative. For M = 0, "
                + "ZMod 0 is the integers and ZMod.val a is Int.natAbs a. This branch includes all odd integers."),
            Node("lowerHalf", "The positive block", DescribeRole.Definition,
                "An odd residue is in the positive block when ZMod.val a < 2M. At M = 0 the positive block is empty."),
            Node("lowerHalfDecidable", "Deciding the positive block", DescribeRole.Definition,
                "For each natural M and odd residue a, decide the natural-number inequality ZMod.val a < 2M."),
            Node("blockSign", "The block sign", DescribeRole.Definition,
                "The real sign is 1 on the positive block and −1 elsewhere. At M = 0 it is always −1."),
            Node("unitPerm", "Multiplication on odd residues", DescribeRole.Definition,
                "For each natural M, multiplication by a unit permutes the full odd-residue subtype, including odd nonunits. "
                + "Multiplication by the inverse unit gives the inverse permutation. At M = 0 the units are 1 and −1."),
            Node("relabel_sum_comparison", "Strict signed rearrangement", DescribeRole.Theorem,
                "Let M be positive and take real weights that decrease strictly with the least nonnegative representative. "
                + "In the relabeled sum, evaluate the block sign at the permuted residue and the weight at the original residue. "
                + "This sum equals the original sum exactly when the permutation preserves both sign blocks. It is strictly smaller "
                + "exactly when some residue changes block."),
            Node("lowerHalf_stabilizer", "Unit multipliers preserving the positive block", DescribeRole.Theorem,
                "For positive M, a unit modulo 4M maps the lower half of the odd residues into itself exactly when its representative "
                + "is 1 or 2M−1. The representative 2M−1 sends each lower-half representative a to 2M−a. The representatives coincide at 1 when M = 1."),
            Node("paperSign", "The sine sign on residues", DescribeRole.Definition,
                "For each natural M and odd residue a, take the real sign of sin(π ZMod.val a / (2M)). "
                + "At M = 0 Lean’s division by zero gives angle zero and the sine sign is zero.", true),
            Node("blockSign_eq_paperSign", "The block and sine signs agree", DescribeRole.Theorem,
                "For positive M, the two signs coincide on each odd residue. The angle lies in (0, π) on the positive block "
                + "and in (π, 2π) on its complement."),
            Node("cotDerivativePolynomial", "Rational cotangent derivative polynomials", DescribeRole.Definition,
                "For each natural index k the polynomial has rational coefficients. Start at X and multiply the preceding polynomial’s derivative by −1−X² at each step."),
            Node("tsum_blockSign_residue_eq_cotDerivativePolynomial", "Evaluation of an odd progression", DescribeRole.Theorem,
                "For positive natural M and n and any odd integer a, sum 1/(a+4Mj)^(2n+1) over integer j in ℂ. "
                + "The result is π^(2n+1) times the rational polynomial of index 2n evaluated in ℂ "
                + "at cot(πa/(4M)), all divided by the product (2n)!·(4M)^(2n+1). Oddness keeps the node away from the poles."),
            Node("paperSeries", "The literal signed Dirichlet series", DescribeRole.Definition,
                "For natural M and n, take the real tsum over odd naturals j of the sine sign at πj/(2M) divided by j^(2n+1). "
                + "These indices are precisely the positive odd integers. The series is summable for M > 0 and n > 0. "
                + "At M = 0 every summand is zero.", true),
            Node("bilateralWeight", "A bilateral weight", DescribeRole.Definition,
                "For natural M and s and an odd residue a, take the real tsum over integer j of 1/(ZMod.val a + 4Mj)^s. "
                + "Lean uses the totalized tsum. For M > 0 the reciprocal-power family is summable when s > 1."),
            Node("paperSeries_eq_half_bilateral", "Half the finite signed sum", DescribeRole.Theorem,
                "For positive M and n the real series equals one half the sum of the sine sign times the bilateral weight of order 2n+1 over all odd residues. Pair each positive odd integer term with its negative in the opposite residue class. "
                + "The odd denominator power and the sine sign both change sign, so the bilateral sum counts each positive term twice."),
            Node("ofReal_bilateralWeight", "Complex form of the bilateral weight", DescribeRole.Lemma,
                "For any natural M and s and odd residue a, casting the real weight to ℂ gives the complex tsum of the same "
                + "reciprocal powers 1/(ZMod.val a + 4Mj)^s over integer j."),
            Node("bilateralWeight_strict", "Strict decrease across odd representatives", DescribeRole.Theorem,
                "For positive M and n, a strictly larger representative has a strictly smaller bilateral weight of order 2n+1. Each bilateral weight is the positive progression weight "
                + "minus the weight of the opposite class. Negation reverses representative order, so the first strictly decreases and the subtracted one strictly increases."))));

    private static DocumentBlock Node(string name, string title, DescribeRole role, string prose,
        bool fromLiterature = false) =>
        Describe.Lean(DescribeId.Create("wei-wei-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.WithoutFormula(),
            fromLiterature ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
