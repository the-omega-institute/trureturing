using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.OrderPolytope;

internal sealed class CubicalSliceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/OrderPolytope/CubicalSlice";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cubical integration transfers finite correlation to real order slices.",
        H("Correlation for real order slices"),
        Blocks(
            Describe.Lean(
            DescribeId.Create("integral-orderslice-truncation"),
            DeclarationHandle.Create(Module + ".integral_orderSlice_truncation"),
            H("Correlation for real order slices"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                    Paragraph(Text("Lebesgue integration on an equal-volume cubical grid gives weighted sums over finite "
                        + "order slices. The grid indicators converge almost everywhere away from the coordinate "
                        + "and comparison boundaries. Dominated convergence transfers the finite truncation "
                        + "inequality to the real slice."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-unitcube-fkg"),
                DeclarationHandle.Create(Module + ".integral_unitCube_fkg"),
                H("Continuous FKG on the unit cube"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Analysis/karlinrinott1980mtp2")),
                Blocks(Paragraph(Text(
                    "Each equal-volume grid represents the weight and the two observables by their "
                    + "values at the left endpoints. This map preserves the coordinatewise meet "
                    + "and join. Finite FKG applied to these values gives the comparison of four "
                    + "weighted sums. Compactness gives a uniform bound for each continuous "
                    + "integrand and dominated convergence passes the comparison to the cube "
                    + "integrals. The omitted endpoint faces have zero product volume."))),
                DescribeRole.Theorem))));
}
