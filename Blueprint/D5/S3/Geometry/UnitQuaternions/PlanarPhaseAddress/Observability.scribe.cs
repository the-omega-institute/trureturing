using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress;

internal sealed class ObservabilityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/Observability.";
    private static readonly LibraryNoteRef Manuscript = LibraryNoteRef.Create("D5/L/Convexity/auriclexa2026angularobservation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Invisible dependence with fixed marginals",
        H("Invisible dependence with fixed marginals"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("angular-label-nullity"),
                DeclarationHandle.Create(Module + "label_invisible_dimension"),
                H("Invisible directions for the raw labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("The free perturbation has 63 by 3 coordinates. After mapping the 256 cells to the ten phase labels of the four-digit table, its observation map has a 180-dimensional kernel."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("angular-masked-nullity"),
                DeclarationHandle.Create(Module + "masked_invisible_dimension"),
                H("Invisible directions for the common mask"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("Coalescing the ten phase labels into their three quarter-turn orbits gives a 187-dimensional kernel on the same fixed-marginal perturbation space."))),
                DescribeRole.Theorem),
            Paragraph(Text("[Chinese manuscript](https://github.com/the-omega-institute/trureturing-books/blob/cad0cc139b42c8758b5f894b91b5db136a1b2fb4/books/omega-unification/zh/ch15-s05-s02-prime-octant-records.md?plain=1#L295) · "
                + "[English manuscript](https://github.com/the-omega-institute/trureturing-books/blob/cad0cc139b42c8758b5f894b91b5db136a1b2fb4/books/omega-unification/en/ch15-s05-s02-prime-octant-records.md?plain=1#L295)")))));
}
