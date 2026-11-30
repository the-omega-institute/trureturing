using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a;

internal sealed class SuccessorColourSymmetryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Colour normalization of ordered successors", H("Colour normalization of ordered successors"), Blocks(
            Describe.Lean(
                DescribeId.Create("normalized-successor-filter"),
                DeclarationHandle.Create("D5/S3/StatisticalMechanics/Potts/CrossedStripDefectsWide/P5a/SuccessorColourSymmetry.eq_filter_of_swap"),
                H("Recovering the ordered successor list"),
                StatementSource.FromAuthor(Disp(Seq(FormulaDsl.Id("next"), Open, FormulaDsl.Id("p"), Close, Sp, Eq, Sp,
                    FormulaDsl.Id("filter"), Open, FormulaDsl.Id("p"), Comma, Sp, FormulaDsl.Id("d"), Close))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/SpinModels/hardin2013a229641")),
                Blocks(Paragraph(Text(
                    "The filtered list contains every column whose transition from the source has cost d, in increasing order. " +
                    "Assume the colour swap preserves costs and transports each stored row up to permutation. " +
                    "If the stored rows are sorted and agree with the filter for every source whose first colour is zero, " +
                    "then they agree with the filter for every source. " +
                    "The inverse swap carries the known permutation back to the original source, where sortedness gives equality."))),
                DescribeRole.Theorem))));
}
