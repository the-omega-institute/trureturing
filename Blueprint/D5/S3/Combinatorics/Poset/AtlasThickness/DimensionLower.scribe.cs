using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.AtlasThickness;

internal sealed class DimensionLowerDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/AtlasThickness/DimensionLower";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Every realizer of a positive-length word order requires at least three ranks.",
            "evidence-not-specified-by-formal-manifest"),
        H("Three ranks are necessary at positive length"),
        Blocks(
            Describe.Lean(DescribeId.Create("no-small-realizer"),
                DeclarationHandle.Create(Module + ".no_small_realizer"),
                H("A common tail forces three distinct reversals"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every positive length m and every d below three, there is no realizer with d ranks. "
                    + "Fix a common tail of length m minus one and vary the first letter. Each lower word is below the two upper words "
                    + "with other indices and incomparable with the upper word of its own index. Each of these three incomparable pairs "
                    + "requires a rank putting the upper word strictly before the lower word. If one rank did this for two indices, the "
                    + "two crossed weak comparisons and the two strict reversals would give a strict cycle. Choosing one reversing rank "
                    + "for each index thus gives an injection from Fin 3 into Fin d."))),
                DescribeRole.Theorem))));
}
