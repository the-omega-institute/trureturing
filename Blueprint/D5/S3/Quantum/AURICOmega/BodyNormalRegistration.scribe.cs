using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class BodyNormalRegistrationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/BodyNormalRegistration";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact homogeneous Gauss normal and meridian registration for rational arc-body rays.",
        H("Rational homogeneous body normal and meridian registration"),
        Blocks(
            Describe.Lean(DescribeId.Create("body-normal-norm-defect"),
                DeclarationHandle.Create($"{Module}.body_normal_norm_defect"),
                H("The homogeneous normal squared-norm defect"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For q=(a,b) with imaginary vector b and registered imaginary length s, "
                    + "the normal numerator is (s(s−a),(a+s)b). Its squared norm minus 2s²(q·q) "
                    + "is ((a+s)²−2s²)(b·b−s²)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("body-meridian-norm-defect"),
                DeclarationHandle.Create($"{Module}.body_meridian_norm_defect"),
                H("The homogeneous meridian squared-norm defect"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The meridian numerator is (s(a+s),(a−s)b). Its squared norm minus "
                    + "2s²(q·q) is ((a−s)²−2s²)(b·b−s²)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("body-normal-meridian-dot"),
                DeclarationHandle.Create($"{Module}.body_normal_meridian_dot"),
                H("The exact normal-meridian overlap defect"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The dot of the two numerators equals (a+s)(a−s)(b·b−s²)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("body-registered-normal-meridian"),
                DeclarationHandle.Create($"{Module}.body_registered_normal_meridian"),
                H("True transverse registration gives equal-length orthogonal normal and meridian"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When b·b=s² both raw vectors have squared norm 2s²(q·q) and their dot vanishes. "
                    + "For positive s,a, after unit normalization these give the actual regular body normal and meridian tangent."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("body-normal-scale"),
                DeclarationHandle.Create($"{Module}.body_normal_scale"),
                H("The normal numerator respects homogeneous scaling"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Simultaneously scaling q and its registered transverse magnitude s by k "
                    + "multiplies the raw normal by k²."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("body-normal-reflection"),
                DeclarationHandle.Create($"{Module}.body_normal_reflection"),
                H("The existing Omega heap implements the Gauss-normal reflection"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On b·b=s², let q' be the existing triad [Im(q),q,1]. "
                    + "The normal numerator with reflected length as equals as times the negative conjugate "
                    + "of the original normal numerator. Under positive a,s, this is the actual ambient reflected normal."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("body-normal-heap"),
                DeclarationHandle.Create($"{Module}.body_normal_heap"),
                H("The actual Gauss normal is an Omega heap operation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the registered transverse magnitude satisfies b·b=s², "
                    + "the raw normal numerator is exactly the existing triad [−s+b,q,1]. "
                    + "On a fixed positive meridian the induced normalized Gauss registration therefore "
                    + "is a fixed half-turn offset of quaternion conjugation."))),
                DescribeRole.Theorem)
        )));
}
