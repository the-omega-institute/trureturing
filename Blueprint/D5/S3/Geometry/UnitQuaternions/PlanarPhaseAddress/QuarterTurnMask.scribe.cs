using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress;

internal sealed class QuarterTurnMaskDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/QuarterTurnMask.";
    private static readonly LibraryNoteRef Manuscript = LibraryNoteRef.Create("D5/L/Convexity/auriclexa2026angularobservation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The three observable masses under the quarter-turn mask",
        H("The three observable masses under the quarter-turn mask"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("angular-quarter-turn-mask"),
                DeclarationHandle.Create(Module + "masked_expectation_by_orbit"),
                H("The masked law depends on three orbit totals"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("A uniform quarter-turn held fixed within a trial replaces each original phase by a uniform draw over its four orbit points. The three orbit masses determine expectations of all functions of this masked phase."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("angular-masked-fourth-moment"),
                DeclarationHandle.Create(Module + "fourth_moment_inverts_orbits"),
                H("The fourth moment recovers the three totals"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("For a normalized label law, the fourth moment gives the mass of the orbit with fourth power one from its real part. Its imaginary part gives the difference of the other two masses. They sum to the remaining mass."))),
                DescribeRole.Theorem),
            Paragraph(Text("[Chinese manuscript](https://github.com/the-omega-institute/trureturing-books/blob/cad0cc139b42c8758b5f894b91b5db136a1b2fb4/books/omega-unification/zh/ch15-s05-s02-prime-octant-records.md?plain=1#L295) · "
                + "[English manuscript](https://github.com/the-omega-institute/trureturing-books/blob/cad0cc139b42c8758b5f894b91b5db136a1b2fb4/books/omega-unification/en/ch15-s05-s02-prime-octant-records.md?plain=1#L295)")))));
}
