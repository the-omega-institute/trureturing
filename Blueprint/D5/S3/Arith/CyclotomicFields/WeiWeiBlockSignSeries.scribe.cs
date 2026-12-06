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
                "For every natural M, take every class modulo 4M whose least nonnegative representative is odd."),
            Node("lowerHalf", "The positive block", DescribeRole.Definition,
                "The representative is less than 2M."),
            Node("lowerHalfDecidable", "Deciding the positive block", DescribeRole.Definition,
                "Decide the strict inequality between natural numbers."),
            Node("blockSign", "The block sign", DescribeRole.Definition,
                "Give the positive block sign one and its complement sign minus one."),
            Node("unitPerm", "Multiplication on odd residues", DescribeRole.Definition,
                "A unit multiplies an odd residue to another odd residue. Its inverse is the inverse permutation."),
            Node("relabel_sum_comparison", "Strict signed rearrangement", DescribeRole.Theorem,
                "Let M be positive and let a permutation act on all odd residues modulo 4M. Weights decrease strictly with the least nonnegative representative. Equality with the original "
                + "weighted sum holds exactly when the permutation preserves both sign blocks. Strict decrease "
                + "holds exactly when some class changes block."),
            Node("lowerHalf_stabilizer", "The two multipliers preserving the positive block", DescribeRole.Theorem,
                "For positive M, a unit modulo 4M maps the lower half of the odd residues into itself exactly when its representative "
                + "is 1 or 2M−1. The second representative acts on this half by reflection."),
            Node("paperSign", "The sine sign on residues", DescribeRole.Definition,
                "Apply the sign of the sine at π times the representative divided by 2M.", true),
            Node("blockSign_eq_paperSign", "The block and sine signs agree", DescribeRole.Theorem,
                "For positive M, the two signs coincide on each odd residue. The angles lie strictly between zero and π or strictly between π and 2π."),
            Node("cotDerivativePolynomial", "Rational cotangent derivative polynomials", DescribeRole.Definition,
                "Start at X. Obtain each successor by multiplying the derivative of the preceding polynomial by −1−X²."),
            Node("tsum_blockSign_residue_eq_cotDerivativePolynomial", "Evaluation of an odd progression", DescribeRole.Theorem,
                "For positive M and n and any odd integer a, the bilateral complex series over integer j with denominator (a+4Mj)^(2n+1) equals "
                + "π^(2n+1) times the polynomial of index 2n at cot(πa/(4M)), divided by (2n)! times (4M)^(2n+1)."),
            Node("paperSeries", "The literal signed Dirichlet series", DescribeRole.Definition,
                "Sum the sine sign at πj/(2M) divided by j^(2n+1) over the positive odd integers j.", true),
            Node("bilateralWeight", "A bilateral weight", DescribeRole.Definition,
                "For an odd residue with representative a, sum the reciprocal s-th powers of a+4Mj over integer j."),
            Node("paperSeries_eq_half_bilateral", "Half the finite signed sum", DescribeRole.Theorem,
                "For positive M and n the real series equals one half the sum of the sine sign times the bilateral weight of order 2n+1 over all odd residues. Pair positive and negative representatives. The odd denominator power and the sine sign "
                + "both change sign, so the bilateral sum counts each positive term twice."),
            Node("ofReal_bilateralWeight", "Complex form of the bilateral weight", DescribeRole.Lemma,
                "For any natural M and s and each odd residue, casting the real weight to the complex numbers gives the series of the complex reciprocal powers."),
            Node("bilateralWeight_strict", "Strict decrease across odd representatives", DescribeRole.Theorem,
                "For positive M and n, a strictly larger representative has a strictly smaller bilateral weight of order 2n+1. Each bilateral weight is the positive progression weight "
                + "minus the weight of the opposite class. The first decreases and the subtracted one increases."))));

    private static DocumentBlock Node(string name, string title, DescribeRole role, string prose,
        bool fromLiterature = false) =>
        Describe.Lean(DescribeId.Create("wei-wei-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.WithoutFormula(),
            fromLiterature ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
