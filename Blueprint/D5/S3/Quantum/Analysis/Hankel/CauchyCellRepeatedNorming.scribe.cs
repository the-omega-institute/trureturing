using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CauchyCellRepeatedNormingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/CauchyCellRepeatedNorming";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A balanced cell operator cannot share a norming contraction across all modulations", H("A balanced cell operator cannot share a norming contraction across all modulations"), Blocks(
            Describe.Lean(DescribeId.Create("cauchy-no-common-norming"),
                DeclarationHandle.Create(Owner + ".no_repeated_modulation_norming"), H("Localized traces rule out simultaneous norming"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("A common norming contraction would force every positive eigenvector to have support disjoint from every negative eigenvector. The vanishing localized traces equate the corresponding positive and negative spectral masses."))),
                DescribeRole.Theorem))));
}
