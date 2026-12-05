using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.LabelledQubit;

internal sealed class DynamicsDocument : IScribeDocumentDefinition
{
    private const string Request = "https://github.com/the-omega-institute/trureturing-requests/issues/1639";
    private const string Source = "https://gist.github.com/loning/dbf887d89e20a0bccbcec2c66aa3c168/26416a7f95021b90ffd636277562c546c0944a33#file-critical-qubit-radius-md";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The critical labelled-qubit beat intertwines signed Bloch amplitudes with squared populations, preserves physical support and purity bounds along every row word, and reaches the maximal single-sheet purity exactly at a pole on the retained axis.",
        H("Dynamics of the critical labelled qubit"),
        Blocks(
            Paragraph(Text("This formalization follows the critical-qubit radius request " + Request + " and its source specification " + Source + ". A row is one of three co-moving Bloch axes. The population state stores the three squared components, while the signed update retains amplitude 1 on the acting row and 1/√8 on the other two rows.")),
            Describe.Lean(
                DescribeId.Create("labelled-qubit-populations-bloch-beat"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/Dynamics.populations_blochBeat"),
                H("Amplitude intertwining"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every acting row and every real signed Bloch amplitude vector, squaring the signed critical Bloch update gives exactly the population beat applied to the componentwise squared amplitudes. The sum of the squared damped amplitudes is the damped squared radius. Squaring gives the common population denominator (1 plus the damped squared radius) squared, while the retention factors square to 1 on the acting row and 1/8 elsewhere."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("labelled-qubit-orbit-physical-support"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/Dynamics.orbit_physical_support"),
                H("Support and purity bounds along an orbit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Start from a physical population, meaning every coordinate is nonnegative and the squared radius is at most one. for every row sequence indexed by natural numbers and every time, the recursively updated population remains physical. A coordinate is positive at that time exactly when it was positive in the preparation, because every retention multiplier is strictly positive. The purity (1 plus squared radius, divided by four) stays between one quarter and one half."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("labelled-qubit-beat-purity-equality"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/Dynamics.beat_purity_eq_half_iff"),
                H("Equality exactly at a pole"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a physical population and an acting row j, the purity after one labelled beat equals one half if and only if the incoming population has q j = 1. Thus the upper purity bound is attained exactly when the incident squared Bloch vector is the pole on the retained axis. The physical hypotheses are part of the theorem statement."))),
                DescribeRole.Theorem))));
}
