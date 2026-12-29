using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.AsymptoticBoundary;
internal sealed class CFMPFacePhaseEnergyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPFacePhaseEnergy", H("Exact finite harmonic detour split energy and potential bounds"), Blocks(
            Describe.Lean(DescribeId.Create("harmonic"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.harmonic"),
                H("Harmonic finite split optimum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Reciprocal of the finite sum of reciprocal positive option weights."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("split-sum"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.split_sum"),
                H("Normalized stationary split"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The reciprocal-weight split has total mass one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("split-cost"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.split_cost"),
                H("Exact harmonic split cost"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The normalized reciprocal-weight split attains the harmonic weighted square cost."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("split-optimal"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.split_optimal"),
                H("Sharp finite weighted square minimum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every unit-sum coefficient assignment has weighted squared cost at least the harmonic value."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("harmonic-mono"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.harmonic_mono"),
                H("Monotonicity of harmonic energy"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Increasing positive option weights does not decrease the harmonic energy."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("strict-subscale"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.strict_subscale"),
                H("Strict subscaling with unit cost"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Scaling continuation costs by a factor greater than one strictly subscales the Bellman value because the unit cost remains fixed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("stationary-slack"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.stationary_slack"),
                H("Stationary energy slack"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A harmonic supersolution pays the exact current squared throughput as a strict potential slack."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("affine-lower"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy.affine_lower"),
                H("Finite horizon interpolation bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The harmonic value at a scaled nonnegative continuation vector is bounded from below by the interpolated harmonic value and the inverse option count. This is the scalar step underlying the written convergence estimate."))), DescribeRole.Theorem))));
}
