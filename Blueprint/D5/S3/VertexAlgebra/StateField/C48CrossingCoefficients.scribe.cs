using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48CrossingCoefficientsDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48CrossingCoefficients.";

    private static DocumentBlock DescribeDeclaration(
        string selector, string title, string statement, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(
            DescribeId.Create("c48-crossing-coefficients-" + selector.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Source + selector), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Binomial extraction of symmetric crossing coefficients",
        H("Binomial extraction of symmetric crossing coefficients"),
        Blocks(
            Paragraph(Text("The extraction is due to lexa-ms, C48CrossingCoefficients.lean at 64e8a6e1e7d9952a3fbbaa957c149a787fe2607e.")),
            DescribeDeclaration("oneSubPow", "The signed binomial power series",
                "For an integer exponent r this is the integral binomial series for the rth power of 1−X.",
                DescribeRole.Definition),
            DescribeDeclaration("crossingDropWeight", "Binomial weights for grade drops",
                "At coordinate h and grade drop s the weight adds the binomial coefficients with upper indices s+(h−3) and s+(h−3)−1 and lower index 2(h−3), with natural-number subtraction.",
                DescribeRole.Definition),
            DescribeDeclaration("signed_choose_negative", "Signed negative binomial coefficients",
                "Multiplying the degree-d binomial coefficient for exponent −(r+1) by (−1) to the dth power gives the ordinary coefficient choosing r from d+r."),
            DescribeDeclaration("crossing_eq_product_moment", "Every symmetric crossing coordinate is a binomial moment",
                "Assume that the product series expands in the terms indexed by i with factor X to the power p−i and (1−X) to the power 2i−6. For 4 ≤ h ≤ p, the coefficient at coordinate h is the weighted sum of product coefficients in degrees d from zero through p−h, using grade drop p−(d+3). The kernel multiplies (1+X) by the (5−2h)th power of (1−X), so the centered contributions from coordinates above h cancel."))));
}
