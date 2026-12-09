using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Hurwitz;

internal sealed class NativeBalancedMaskDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Hurwitz/NativeBalancedMask.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two literal Hurwitz gates implement each signed coordinate half-turn.",
        H("Native quaternion half-turns"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-letter-half-turn"),
                DeclarationHandle.Create(Module + "action_pair"),
                H("Two-letter realization on rational quaternions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In the existing gate numbering the chronological first and second "
                    + "gate pairs are (27, 18), (45, 9), and (54, 36) for the i, j, and k axes. "
                    + "On both sides the rotor product is the corresponding coordinate "
                    + "unit, so the composite acts by its conjugation on every input."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("single-letter-separation"),
                DeclarationHandle.Create(Module + "action_probe_ne"),
                H("A common probe separates every single letter"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At the rational quaternion 1 + 2i + 3j + 4k, every single "
                    + "literal gate has a different signed output from each coordinate "
                    + "half-turn."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("scalar-reflection-exchange"),
                DeclarationHandle.Create(Module + "reflect_left"),
                H("The scalar-line reflection exchanges multiplication sides"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The signed scalar-line reflection is minus quaternion conjugation. "
                    + "Composing it on both sides of left multiplication gives right "
                    + "multiplication by the conjugate multiplier."))),
                DescribeRole.Theorem))));
}
