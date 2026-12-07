using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress;

internal sealed class HarmonicsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/Harmonics.";
    private static readonly LibraryNoteRef Manuscript = LibraryNoteRef.Create("D5/L/Convexity/auriclexa2026angularobservation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Harmonic identification of the ten phase masses",
        H("Harmonic identification of the ten phase masses"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("angular-five-harmonics"),
                DeclarationHandle.Create(Module + "five_harmonics_identify"),
                H("Five harmonic orders determine the label law"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("Two real vectors of label masses with equal normalization and equal complex moments of orders one through five agree. Conjugacy supplies the negative orders for an invertible Vandermonde system."))),
                DescribeRole.Theorem),
            Paragraph(Text("[Chinese manuscript](https://github.com/the-omega-institute/trureturing-books/blob/cad0cc139b42c8758b5f894b91b5db136a1b2fb4/books/omega-unification/zh/ch15-s05-s02-prime-octant-records.md?plain=1#L295) · "
                + "[English manuscript](https://github.com/the-omega-institute/trureturing-books/blob/cad0cc139b42c8758b5f894b91b5db136a1b2fb4/books/omega-unification/en/ch15-s05-s02-prime-octant-records.md?plain=1#L295)")))));
}
