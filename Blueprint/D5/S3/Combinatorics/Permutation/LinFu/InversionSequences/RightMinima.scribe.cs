using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences;

internal sealed class LinFuInversionSequencesRightMinimaDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict right minima correspond to the weighted zero-threshold tree statistic.",
        H("Strict right minima and the zero threshold"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-inversion-sequences-right-minima"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/RightMinima.treeEquiv_strictRmin_C_zero"),
                H("Strict right minima and the zero threshold"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Count a sequence entry exactly when it is smaller than every later entry. Under left growth the corresponding weighted word count tracks nonroot branches and first-slot unary expansions with the required initial term. This is C at threshold zero, including the empty word."))),
                DescribeRole.Theorem)),
        []));
}
