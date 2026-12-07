using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress;

internal sealed class ForwardQueriesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ForwardQueries.";
    private static readonly LibraryNoteRef Manuscript = LibraryNoteRef.Create("D5/L/Convexity/auriclexa2026angularobservation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Forward-query impossibility and the Ramsey readout",
        H("Forward-query impossibility and the Ramsey readout"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("angular-ramsey-readout"),
                DeclarationHandle.Create(Module + "ramsey_coherence"),
                H("Balanced Ramsey coherence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("The off-diagonal entry of the averaged balanced two-arm state for j forward queries is the order-j moment divided by two, with the entry orientation fixed by the arms."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("angular-four-forward-queries"),
                DeclarationHandle.Create(Module + "four_queries_cannot_identify_positive_tables"),
                H("Four forward queries leave positive preparations indistinguishable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("Every strictly positive probability table has an alternative strictly positive table with the same marginals and different phase probabilities that gives the same averaged output for every circuit with finite ancillas, phase-independent preparation and controls, and at most four forward diag(1,z) calls to the same unmasked phase at zero delay."))),
                DescribeRole.Theorem),
            Paragraph(Text("[Chinese manuscript](https://github.com/the-omega-institute/trureturing-books/blob/cad0cc139b42c8758b5f894b91b5db136a1b2fb4/books/omega-unification/zh/ch15-s05-s02-prime-octant-records.md?plain=1#L295) · "
                + "[English manuscript](https://github.com/the-omega-institute/trureturing-books/blob/cad0cc139b42c8758b5f894b91b5db136a1b2fb4/books/omega-unification/en/ch15-s05-s02-prime-octant-records.md?plain=1#L295)")))));
}
