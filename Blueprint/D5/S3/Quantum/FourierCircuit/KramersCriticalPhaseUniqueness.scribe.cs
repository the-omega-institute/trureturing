using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class KramersCriticalPhaseUniquenessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "KramersCriticalPhaseUniqueness", H("KramersCriticalPhaseUniqueness exact theorem scope"), Blocks(
            Describe.Lean(DescribeId.Create("near-critical-scalar-no-repeat-flip"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersCriticalPhaseUniqueness.near_critical_scalar_no_repeat_flip"),
                H("Near critical scalar no repeat flip"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact conservative scalar inequalities exclude the repeat-flip branch in a near-critical band."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-near-critical-two-phase-first"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersCriticalPhaseUniqueness.actual_near_critical_two_phase_first"),
                H("Actual near critical two phase first"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the actual first physical incident near criticality, distinct phases cannot both pass both exact mean gates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gate-mean-alpha-swap"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersCriticalPhaseUniqueness.gateMeanAlpha_swap"),
                H("Gatemeanalpha swap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal alpha gate is invariant under incident swap with conjugated phase."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gate-mean-beta-swap"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersCriticalPhaseUniqueness.gateMeanBeta_swap"),
                H("Gatemeanbeta swap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal beta gate is invariant under incident swap with conjugated phase."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-near-critical-two-phase-either"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersCriticalPhaseUniqueness.actual_near_critical_two_phase_either"),
                H("Actual near critical two phase either"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For either near-critical actual incident, two different phases on the same supplied unit cubic cannot both satisfy both mean gates."))), DescribeRole.Theorem))));
}
