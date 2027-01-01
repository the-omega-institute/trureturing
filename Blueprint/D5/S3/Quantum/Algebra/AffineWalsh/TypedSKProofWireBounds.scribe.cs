using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class TypedSKProofWireBoundsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Algebra/AffineWalsh/TypedSKProofWireBounds.";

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
                "Take a code that fits the fixed width and that the original certificate decoder reads as a subject and evidence. "
                + "At the common budget, the original instruction table and circuit both halt with a true "
                + "halt bit and the same complete tape. Reading that tape yields the actual verifier verdict, "
                + "which can be a rejection. The first return budget is the number of continuing steps plus one. "
                + "The last continuing boundary already has the complete terminal tape. Every continuing prefix "
                + "uses at most that many steps and no more explicit cells than the terminal tape. "
                + "The terminal tape size is at most the common cell bound. The common budget and cell bound "
                + "can come from different submissions."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("typed-sk-proof-wire-bounds-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
