using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CauchyCellFourierSeparationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/CauchyCellFourierSeparation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fourier separation of unit-cell vectors", H("Fourier separation of unit-cell vectors"), Blocks(
            Describe.Lean(DescribeId.Create("cauchy-cell-fourier-separation"),
                DeclarationHandle.Create(Owner + ".ae_cell_disjoint_of_modulations_zero"), H("Vanishing modulated overlaps imply disjoint support"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Fourier/srivastava2026fourier")), Blocks(Paragraph(Text("The product of two square-integrable functions is integrable. Its circle Fourier coefficients are the modulated overlaps between their cell vectors. The uniqueness theorem makes that product zero almost everywhere."))),
                DescribeRole.Theorem))));
}
