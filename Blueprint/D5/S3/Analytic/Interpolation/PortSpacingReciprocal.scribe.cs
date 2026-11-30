using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Interpolation;

internal sealed class PortSpacingReciprocalDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Interpolation/PortSpacingReciprocal";
    private const string Digest =
        "Barycentric moments and reciprocal sums at arbitrary distinct pole offsets.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.LinearAlgebra.Lagrange")),
        H("Barycentric moments and reciprocal sums"),
        Blocks(
            Paragraph(Text("For a nonempty finite set of distinct real offsets uⱼ, each barycentric "
                + "weight wⱼ is the reciprocal of the product of uⱼ−uᵢ over the other offsets. "
                + "Lagrange interpolation computes their moments and reciprocal readouts. "
                + "The formulas with a zero normalization mass use Lean's convention that division by zero "
                + "is zero. The normalization theorems identify when the mass is positive.")),
            Theorem("moments", "sum_weight_mul_pow",
                "Moments through the top interpolation degree",
                "For k below the number of nodes, the weighted sum of uⱼ^k is the top "
                + "coefficient of the interpolating monomial in that degree range. It is zero "
                + "below the top degree and one at the top degree."),
            Theorem("affine-reciprocal", "sum_nodalWeight_div_affine",
                "Partial fractions at affine pole offsets",
                "Assume each b+εuⱼ is nonzero. The sum of wⱼ/(b+εuⱼ) is "
                + "(−ε)^(card−1) divided by the product of all b+εuⱼ. At ε=0 this follows "
                + "from the zeroth moment, including the single-node case."),
            Theorem("polynomial-numerator", "sum_nodalWeight_mul_eval_div_affine",
                "Partial fractions with a polynomial numerator",
                "If Q has degree at most card−1, replacing wⱼ by wⱼ Q(−εuⱼ) multiplies "
                + "the product formula by Q(b). Distinct offsets and nonzero denominators "
                + "are still required."),
            Theorem("zero-residue-sum", "sum_nodalWeight_mul_eval_eq_zero",
                "Zero total residue below the top degree",
                "For degrees strictly below card−1, the sum of wⱼ Q(−εuⱼ) vanishes. "
                + "The coefficient at the top interpolation degree of Q(−εX) vanishes."),
            Theorem("confluent-laws", "limiting_laws_normalized",
                "Normalization of the alternating weights",
                "For d+1 strictly increasing offsets with odd d, the weights are positive "
                + "on odd indices and negative on even indices, indexed from zero. "
                + "Their total is zero. Dividing each parity's unsigned weights by the "
                + "positive odd mass gives two probability laws."),
            Theorem("normalized-moments", "limiting_laws_moment",
                "Moments of the normalized signed readout",
                "For k≤d the moment of the odd-minus-even normalized weights vanishes below d "
                + "and is the reciprocal of the odd mass at degree d. The moment identity "
                + "uses strictly increasing offsets. Odd d ensures a positive normalizer and gives the probability interpretation."),
            Theorem("shifted-reciprocal", "limiting_laws_shifted_reciprocal",
                "A common displacement of the pole offsets",
                "For strictly increasing offsets, replace uⱼ in the denominators by ξ+uⱼ. If all denominators "
                + "are nonzero, the odd-minus-even readout is (−ε)^d divided by the odd mass "
                + "and the product of the displaced denominators."),
            Theorem("prescribed-laws", "prescribed_laws_normalized",
                "Probability laws from positive numerator values",
                "For odd d, strictly increasing offsets, and degree Q strictly below d, require "
                + "Q(−εuⱼ)>0 at every node. These factors preserve the parity signs and the "
                + "strict degree bound balances the two masses. The common mass is positive."),
            Theorem("prescribed-reciprocal", "prescribed_laws_reciprocal",
                "The scalar reciprocal difference with a prescribed numerator",
                "Under strict increase, degree Q at most d, and nonzero denominators, the "
                + "difference is (−ε)^d Q(b) divided by the odd mass and the product of "
                + "the denominators. The separate normalization theorem gives conditions "
                + "for reading the weights as probability laws."))));

    private static DocumentBlock Theorem(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
