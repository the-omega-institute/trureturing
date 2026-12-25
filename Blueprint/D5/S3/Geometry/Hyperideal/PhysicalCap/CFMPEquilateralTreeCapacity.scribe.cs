using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPEquilateralTreeCapacityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual equilateral hyperideal angle derivative and owner-star capacity",
        H("Actual equilateral hyperideal angle derivative and owner-star capacity"), Blocks(
            Describe.Lean(DescribeId.Create("actual-regular-angle-derivative"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEquilateralTreeCapacity.actual_regular_angle_derivative"),
                H("Exact true angle derivative at regular raw length three"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Differentiate the actual protected six-slot Gram and cofactor angle along arbitrary differentiable raw cosh-length coordinates at the equilateral point. The own, opposite and adjacent derivatives are respectively 9/40, 1/8 and negative 3/40. Physical length derivatives follow by composition with cosh."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-regular-gram-certificate"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEquilateralTreeCapacity.actual_regular_gram_certificate"),
                H("Positive actual regular Gram and exact angle denominator"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At the true raw length three the Gram value is 512, the sine numerator denominator is 64, and the literal angle cosine is 3/5. The exact normalization uses the protected sinh-Gram cancellation theorem."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-regular-maximum-direction"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEquilateralTreeCapacity.actual_regular_maximum_direction"),
                H("A genuine selected-angle maximum perturbation has negative derivative"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Increasing the selected raw length and its four adjacent lengths while decreasing the opposite length gives the actual negative angle derivative, ruling out unconditional row absolute diagonal dominance at this point."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-owner-star-endpoint-capacity"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEquilateralTreeCapacity.literal_owner_star_endpoint_capacity"),
                H("Literal owner-star outgoing perturbations straddle their common regular cone target"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual frozen owner degree bound and physical derivative formula give uniform signed regular ray slopes, despite arbitrary bounded incoming directions. Under the stated finite Taylor-error bounds the two actual angle-star endpoints strictly straddle the identical regular cone target. Uniform geometric Taylor error and recursive construction on the infinite incidence tree are separate written mathematics. The regular cone target is degree-dependent and not simultaneous full-turn."))), DescribeRole.Theorem))));
}
