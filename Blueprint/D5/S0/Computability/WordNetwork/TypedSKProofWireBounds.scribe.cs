using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class TypedSKProofWireBoundsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/TypedSKProofWireBounds.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Resource bounds for submissions to the original typed SK verifier.",
        H("Verification budgets for positive proof certificates"),
        Blocks(
            Theorem("wire_bounds_iff", "Least common bounds for a certificate width",
                "Fix the caller's ordered context, the declared type and the wire width. "
                + "Decode the unsigned values in that width with the original positive certificate decoder. "
                + "For the decoded submissions, take the largest first-return budget and the largest "
                + "complete terminal tape size, each in its own coordinate. An empty class has both bounds zero."),
            Theorem("wire_width_mono", "Larger widths admit the earlier class",
                "For the same context and declared type, increasing the input width cannot decrease "
                + "either common bound."),
            Theorem("decoded_terminal", "One budget for both original runners",
                "At the common budget, the original instruction table and circuit return the same terminal tape. "
                + "The tape reads back the actual verifier verdict, including a rejected submission when applicable. "
                + "The terminal tape also occurs at the last continuing boundary, so its size is the peak "
                + "explicit size of that particular run. The two class bounds may come from different submissions."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("typed-sk-proof-wire-bounds-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
