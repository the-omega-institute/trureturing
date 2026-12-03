using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.ProjectiveSimulation;

internal sealed class EvenSignDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Resource/routhorodeckibhattacharya2026projectivesimulation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact even-sign noise thresholds.",
        H("Exact even-sign noise thresholds"),
        Blocks(
            Describe.Lean(DescribeId.Create("evensign-effects"),
                DeclarationHandle.Create(Prefix + "effects"), H("Even-sign source effects"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The four sign labels are the rows of (A30). The effect with local visibility t is one quarter of the sum of the identity and the Pauli combination of the signed lengths scaled by t."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("evensign-born-eq-target"),
                DeclarationHandle.Create(Prefix + "born_eq_target"), H("Singlet trace identity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For every real triple a, real local scalars x and y, source visibility v in [0,1], and pair of four-outcome labels, the real part of the trace of the noisy singlet times the tensor product of the two local matrices equals the target expression with parameter vxy. Its numerator is one minus vxy times the signed sum of squared lengths and its denominator is sixteen."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("evensign-source-measurement"),
                DeclarationHandle.Create(Prefix + "source_measurement"), H("Normalized source POVM"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For positive squared lengths that sum to one and source visibility in the closed unit interval, the four effects at local visibility one are positive semidefinite and sum to the identity. Their joint probability on the noisy singlet is one minus the visibility times the signed sum of the squared lengths, divided by sixteen."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("evensign-threshold-attainment"),
                DeclarationHandle.Create(Prefix + "threshold_attainment"), H("Attainment by edge measurements"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive lengths with twice every length at most S, independently mixed edge PVMs on the ideal singlet give the target at 2/S squared. The dominant construction for coordinate k gives the target at the reciprocal of a(k) squared plus (S minus a(k)) squared. Each of the two edges of a given type receives half the corresponding type weight."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("evensign-exact-threshold"),
                DeclarationHandle.Create(Prefix + "exact_threshold"), H("Exact critical visibility"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For all positive triples and nonnegative v, the target is realizable exactly for v at most 2/S squared in the triangle regime. For every coordinate k with twice its length at least S, it is realizable exactly for v at most the reciprocal of a(k) squared plus (S minus a(k)) squared. At the common boundary, a(k) and S minus a(k) both equal S/2, so the dominant denominator is S squared divided by two. The noise fraction is one minus the visibility."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("evensign-visibility-endpoints"),
                DeclarationHandle.Create(Prefix + "visibility_endpoints"), H("Zero and unit visibility"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive lengths with squared sum one, the target at zero visibility is realizable and the target at unit visibility is excluded."))),
                DescribeRole.Theorem))));
}
