using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Schur;

internal sealed class TwoClockRankNoiseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two readings control residue rank when the action on each range has a known lower bound.",
        H("Rank separation from noisy Schur matrices"),
        Blocks(Describe.Lean(
            DescribeId.Create("two-clock-rank-noise"),
            DeclarationHandle.Create("D5/S3/Quantum/Matrix/Schur/TwoClockRankNoise.rank_separation"),
            H("Rank separation with separate visible operators"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let A, B, P, Q, Y and Z be operators on a finite-dimensional real normed "
                    + "space, with P and Q of different ranks. On the range of P assume "
                    + "‖Pv‖ ≥ γ‖v‖, and on the range of Q assume ‖Qv‖ ≥ γ‖v‖. "
                    + "Let A + sP and B + sQ each lie within ε of Y in operator norm, "
                    + "and let A + tP and B + tQ each lie within ε of Z. Then "
                    + "|s − t|γ ≤ 4ε.")),
                Paragraph(Text(
                    "The restriction of the lower-rank operator to the range of the "
                    + "higher-rank one has a nonzero kernel. Applying the operator difference "
                    + "to a vector in this kernel gives a norm of at least γ. Differencing "
                    + "the readings eliminates the visible operators and bounds the gain-scaled "
                    + "difference by the sum of the four errors.")),
                Paragraph(Text(
                    "In the known single-pole Schur model at p, the gain at frequency x is "
                    + "1/(x − p). A positive semidefinite residue satisfies the range bound "
                    + "when its smallest nonzero eigenvalue is at least γ."))),
            DescribeRole.Theorem)),
        []));
}
