using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class SikoraCollapseSingletonDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/SikoraCollapseSingleton.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Algebra/sikora2026alon");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Successive singleton insertions preserve a bounded nonzero coefficient.",
        H("Singleton parts in the collapsed polynomial"),
        Blocks(
            Describe.Lean(DescribeId.Create("coeff-extend-sizes-at-cap"),
                DeclarationHandle.Create(Prefix + "coeff_extendSizes_at_cap"),
                H("Extending a coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "If the cap is at least the final number of parts minus one, a nonzero coefficient under that cap " +
                    "extends to a nonzero coefficient under the same cap after adding the singleton parts. Each new " +
                    "exponent is the number of parts present just before that insertion."))),
                DescribeRole.Theorem))));
}
