using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.PochhammerDeformation;

internal sealed class ProductIdentityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/PochhammerDeformation/ProductIdentity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted Pochhammer Product",
        H("Weighted Pochhammer Product"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("productidentity-weight"),
                DeclarationHandle.Create(Prefix + "weight"),
                H("Derivative product weight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The kth weight is the reciprocal of k! times the rising Pochhammer factor (a)_k."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("productidentity-star"),
                DeclarationHandle.Create(Prefix + "star"),
                H("Weighted derivative product"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sum runs through the degree of Q. Its kth summand is the weight times [X(1+X)]^k times the kth derivatives of P and Q."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("productidentity-star-eq-sum-min"),
                DeclarationHandle.Create(Prefix + "star_eq_sum_min"),
                H("Truncation at the smaller degree"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Derivatives vanish above their polynomial degree, so the sum stops at min(deg P, deg Q)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("productidentity-l-op-mul"),
                DeclarationHandle.Create(Prefix + "lOp_mul"),
                H("Product identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a>0 the transform of f*g is star applied to the two transforms. Polynomial induction on f reduces the proof to constants, addition, and multiplication by X. The frozen linear-factor identity gives the transform recurrence for multiplication by X. Telescoping the weighted derivative sum gives the corresponding recurrence for star."))),
                DescribeRole.Theorem))));
}
