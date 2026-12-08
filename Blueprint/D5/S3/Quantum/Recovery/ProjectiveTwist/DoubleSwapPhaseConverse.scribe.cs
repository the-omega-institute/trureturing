using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class DoubleSwapPhaseConverseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coherent phase reconstruction in the double-swap chart",
        H("Coherent phase reconstruction in the double-swap chart"), Blocks(
            Describe.Lean(DescribeId.Create("double-swap-phase-equivalence"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse.phase_equivalence"),
                H("The positive gap identities characterize four distinct phases"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact identities force all four gaps below or at the antipodal cap. Real square roots reconstruct the actual ordered reflected pairs, including the vanishing real-part endpoint, and the four labels are distinct."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("double-swap-phase-orbit-unique"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse.orbit_unique"),
                H("Only common sign and conjugation are left undetermined"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The real parts share a common sign choice, and the imaginary parts independently share a common sign choice. These are the two gauge symmetries. This does not identify the original oriented source tensor or impose stationarity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("double-swap-subquarter-source-screen"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse.source_screen"),
                H("A source overlap condition excludes all subquarter errors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the second cross gap is already at least three quarters at the first cross gap's zero, it cannot be within the coherent cap at any positive-gap scale. The denominator-free form uses only the two fixed squared overlaps, without solving for a twist or a quartic."))), DescribeRole.Theorem))));
}
