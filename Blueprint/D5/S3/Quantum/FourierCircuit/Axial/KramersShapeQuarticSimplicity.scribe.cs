using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit.Axial;
internal sealed class KramersShapeQuarticSimplicityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "KramersShapeQuarticSimplicity", H("Exact intrinsic shape-quartic discriminant and root simplicity"), Blocks(
            Describe.Lean(DescribeId.Create("shape-discriminant-factor"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersShapeQuarticSimplicity.shape_discriminant_factor"),
                H("Formal quartic discriminant factors into three minimal-shape factors"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit universal quartic discriminant formula, applied to the exact shape coefficients and elementary symmetric shape sums, equals the negative constant times the squared positive-sum factor and the squared product of the three cubic minimal-shape differences. The identity has no degree or positivity premise."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shape-discriminant-neg"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersShapeQuarticSimplicity.shape_discriminant_neg"),
                H("Nonminimal positive shapes have strictly negative formal discriminant"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any three positive real shapes each having cube different from two, the factored formal discriminant is strictly negative; no separate leading-coefficient condition is required."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shape-quartic-root-simple"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersShapeQuarticSimplicity.shape_quartic_root_simple"),
                H("Every actual nonminimal shape-quartic root has nonzero polynomial slope"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The terminal theorem works with the literal protected shapeQuartic definition and its explicit polynomial derivative expression. A root where both vanish forces the formal discriminant zero by solving for the linear and constant coefficients and an exact polynomial identity, contradicting strict negativity. It includes any leading-degree drop, without an assumed nonzero leading coefficient. The analytic interpretation as physical face-root simplicity and its consequences for global quaternionic extension criticality remain written mathematics."))), DescribeRole.Theorem)
        )));
}
