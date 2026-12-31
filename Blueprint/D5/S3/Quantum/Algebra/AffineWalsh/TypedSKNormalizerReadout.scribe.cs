using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class TypedSKNormalizerReadoutDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Algebra/AffineWalsh/TypedSKNormalizerReadout.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fixed six-state program returns the complete result of the bounded SK normalizer.",
        H("Normalization on the six-state tape"),
        Blocks(
            Theorem("bounded_readout", "Read the result at the common outer halt",
                "Load the fixed normalizer with any original bit string and source budget. "
                + "The table and its circuit agree at every outer budget. They exhaust each "
                + "outer budget below their first nonempty result. At that budget both halt "
                + "with decision true and return the same complete terminal tape. At any "
                + "actual halt of either controller the decision is true and the tape decodes "
                + "to the complete source result "
                + "in the M1 frame, including an error when the source budget runs out."),
            Theorem("terminal_readout", "Recover the normal form of a typed term",
                "For a typing judgment, the source reaches a unique well-typed normal form "
                + "at a positive threshold, bounded by the shared loop budget for the stack "
                + "run. The source has no result before that threshold. For every submitted "
                + "source budget the two outer controllers halt at their first common outer "
                + "budget with decision true and the same complete tape. The tape decodes to source "
                + "exhaustion below the threshold, or to the affirmative decision and the "
                + "entire encoded context and normal term at or above it."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
