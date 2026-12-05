using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Nijenhuis;

internal sealed class ReverseAttachmentDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Nijenhuis/ReverseAttachment";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reverse attachment at a simple zero-eigenvalue wall.",
        H("Reverse attachment at a simple zero-eigenvalue wall"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("reverseattachment-roots-chart"),
                DeclarationHandle.Create(Module + ".roots_chart"),
                H("The ordered companion cotangent chart"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Positive discriminant defines the ordered roots x>y. The companion coordinates are w=−x−y and z=xy. Pulling back the original cotangent coordinates and then applying the companion phase map recovers the entire original state."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reverseattachment-roots-companion"),
                DeclarationHandle.Create(Module + ".roots_companion"),
                H("Recovery of the ordered separated coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For y<x, the discriminant square root of the companion configuration is x−y. Recovering the ordered roots and their cotangent coordinates gives the original separated state."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reverseattachment-liftedfield-smooth"),
                DeclarationHandle.Create(Module + ".liftedField_smooth"),
                H("The lifted field is continuously differentiable"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At a state with x>0 the analytic lifted Hamiltonian has a continuously differentiable canonical field, including through u=0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reverseattachment-originalside-unique"),
                DeclarationHandle.Create(Module + ".originalSide_unique"),
                H("Uniqueness in the original physical time"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A germ on a fixed side has original Hamiltonian and first-integral levels E and J. Its companion base point and tangential momentum tend to (−a,0,−p). For a>0 and c(0)>0, two such germs coincide near the endpoint. The proof uses the signed root as an independent variable and carries the original physical time as a dependent variable in the locally Lipschitz system."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reverseattachment-outward-tendsto"),
                DeclarationHandle.Create(Module + ".outward_tendsto"),
                H("The change from outward parameter to physical time"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiplying the positive outward parameter by a nonzero time orientation sends its right-hand limit to the punctured physical-time limit."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reverseattachment-reverse-attachment"),
                DeclarationHandle.Create(Module + ".reverse_attachment"),
                H("Both physical germs share a signed lift"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a>0, c(0)>0, P²=8c(0) and p²/2+c(a)/a=aE−J, the canonical lift supplies the unique germ on each original time side. The inverse of the integral clock preserves the side and has derivative 1/u² away from the wall. The construction works for both signs of P and for p=0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reverseattachment-originalside-wall-energy"),
                DeclarationHandle.Create(Module + ".originalSide_wall_energy"),
                H("The wall energy equation is necessary"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every original germ with these simple wall limits satisfies the same wall energy equation. The fold bounds the lifted normal momentum and preserves the second level in the limit."))),
                DescribeRole.Theorem))));
}
