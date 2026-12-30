using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit.Axial;
internal sealed class KramersLargerShapeSlopeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "KramersLargerShapeSlope", H("Universal larger-neighbor shape slope negativity"), Blocks(
            Describe.Lean(DescribeId.Create("centered-support-skew-upper"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersLargerShapeSlope.centered_support_skew_upper"),
                H("Positive skew is bounded by the literal upper support margin"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For three centered real numbers bounded above by a nonnegative margin, their product is at most one quarter of the cube of that margin. All sign patterns are included, and this bound is consumed by the variance-slope inequality below."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("larger-shape-slope-neg"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersLargerShapeSlope.larger_shape_slope_neg"),
                H("Exact larger-neighbor slope expression is negative"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual complementary Heron expressions and strict centered-discriminant inequality bound both component mode slopes. Together with the literal centered support skew bound, this proves strict negativity of the displayed larger-neighbor variance-slope expression at a mean of at least one half. The derivative expression itself is the paper's explicit differentiation at fixed normalized skew and mean; HasDerivAt is not asserted here."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-component-larger-shape-slope-neg"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersLargerShapeSlope.actual_component_larger_shape_slope_neg"),
                H("Protected component profile supplies the negative slope"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual complex component row uses the protected mean, variance and skew definitions of KramersAnchorShapeElimination. Positive discriminant gives positive variance; the literal support bound and centered product discharge the scalar hypotheses with the actual normalization scale."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-complementary-larger-shape-slope-neg"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersLargerShapeSlope.actual_complementary_larger_shape_slope_neg"),
                H("Actual complementary rows remove the mean chart restriction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The final theorem uses literal complementary squared masses and protected centered profile definitions. Exchanging the component rows negates skew and complements mean, preserves variance and discriminant, interchanges Heron gates and leaves the larger-shape slope expression unchanged. It covers every mean in the physical interval. The actual Fourier tensor attachment identifying this expression as the larger-neighbor shape derivative, and the implication for corank-one quaternionic extension criticalities, remain written mathematics; no quartet exclusion is asserted."))), DescribeRole.Theorem)
        )));
}
