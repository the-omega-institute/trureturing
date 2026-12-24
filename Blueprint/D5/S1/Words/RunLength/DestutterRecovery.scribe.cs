using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.RunLength;

internal sealed class DestutterRecoveryDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/RunLength/DestutterRecovery.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A run index decodes each letter, and all interior indices are needed for uniform recovery.",
        H("Recovery from destuttering and prefix run indices"),
        Blocks(
            Describe.Lean(DescribeId.Create("prefix-change-index"),
                DeclarationHandle.Create(Prefix + "prefixChanges"), H("Prefix run index"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Given decidable equality, take the prefix through the supplied "
                    + "zero-based position, collapse each constant run by List.destutter with disequality, "
                    + "and subtract one in the natural numbers from the resulting length."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("destutter-index-recovers-letter"),
                DeclarationHandle.Create(Prefix + "getElemOpt_destutter_prefixChanges"),
                H("Recover a letter by its prefix run index"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every valid position in a finite list over a type with decidable "
                        + "equality, the optional lookup in its fully destuttered list at the prefix run "
                        + "index equals the optional lookup at the original position.")),
                    Paragraph(Text("The recursion on the source list either absorbs an equal neighbor "
                        + "or adds one letter to the compressed prefix and the compressed list. "
                        + "The selected letter stays synchronized in both branches."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("destutter-sampling-exact-condition"),
                DeclarationHandle.Create(Prefix + "sampled_recovery_iff"), H("Sharp sampling condition"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a length and a set of valid positions in words of that length, "
                        + "over a type with decidable equality and two distinct elements. Equality of "
                        + "the compressed lists and equality of the sampled prefix run indices force "
                        + "equality of the original lists exactly when every interior position is sampled.")),
                    Paragraph(Text("The initial run index is zero, and the final run index follows from "
                        + "the compressed length. When an interior index is absent, shift a single "
                        + "change between two distinct letters by one position. Both compressed "
                        + "lists agree, and their prefix run indices differ only at the absent position."))),
                DescribeRole.Theorem))));
}
