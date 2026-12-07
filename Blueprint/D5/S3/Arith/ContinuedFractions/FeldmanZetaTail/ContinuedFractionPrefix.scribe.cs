using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ContinuedFractions.FeldmanZetaTail;

internal sealed class ContinuedFractionPrefixDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/ContinuedFractionPrefix";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Asymptotics/feldman2026anomalous");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The reciprocal-and-floor algorithm computes the initial coefficients of the Möbius family.",
        H("Actual continued-fraction coefficients of the Möbius family"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("feldman-mobius-sqrt-prefix"),
                DeclarationHandle.Create(Module + ".sqrt_mobSq_prefix"),
                H("The head and first three partial quotients"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a natural t ≥ 1 and real x > 1, the regular continued fraction of "
                        + "√mobSq(t, x) begins [0; t, 2t, ⌊x⌋]. In Mathlib, GenContFract.of has head 0 "
                        + "and its stream entries at indices 0, 1, and 2 are the pairs (1, t), (1, 2t), "
                        + "and (1, ⌊x⌋), respectively.")),
                    Paragraph(Text("The square root is the positive ratio (1 + 2tx)/(t + (2t² + 1)x). "
                        + "The first three fractional parts are that ratio, x/(1 + 2tx), and 1/x. "
                        + "They all lie strictly between zero and one, so the algorithm reaches x. "
                        + "If x is integral, the algorithm terminates after recording its floor."))),
                DescribeRole.Theorem))));
}
