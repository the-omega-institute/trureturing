using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class PieriStraighteningDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Adjacent equal rows cancel by a transposition after isolating the asymmetric boundary roots. Iterating the transfer restores the earlier erasures and tracks the surviving endpoint.", H("PieriStraightening"), Blocks(
            Paragraph(Text("Adjacent equal rows cancel by a transposition after isolating the asymmetric boundary roots. Iterating the transfer restores the earlier erasures and tracks the surviving endpoint.")),
            Describe.Lean(DescribeId.Create("pieristraightening-finiterootproduct"),
                DeclarationHandle.Create(Module + ".finiteRootProduct"), H("finiteRootProduct"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pieristraightening-evalfiniteroots"),
                DeclarationHandle.Create(Module + ".evalFiniteRoots"), H("evalFiniteRoots"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pieristraightening-evalfiniteroots-erase"),
                DeclarationHandle.Create(Module + ".evalFiniteRoots_erase"), H("evalFiniteRoots_erase"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pieristraightening-evalfiniteroots-twin"),
                DeclarationHandle.Create(Module + ".evalFiniteRoots_twin"), H("evalFiniteRoots_twin"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pieristraightening-evalfiniteroots-twin-zero"),
                DeclarationHandle.Create(Module + ".evalFiniteRoots_twin_zero"), H("evalFiniteRoots_twin_zero"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pieristraightening-incrementedrowroots"),
                DeclarationHandle.Create(Module + ".incrementedRowRoots"), H("incrementedRowRoots"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pieristraightening-boundaryinto"),
                DeclarationHandle.Create(Module + ".boundaryInto"), H("boundaryInto"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pieristraightening-integerrows"),
                DeclarationHandle.Create(Module + ".integerRows"), H("integerRows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pieristraightening-raisingboundary"),
                DeclarationHandle.Create(Module + ".raisingBoundary"), H("raisingBoundary"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pieristraightening-adjacentrowsuffix"),
                DeclarationHandle.Create(Module + ".AdjacentRowSuffix"), H("AdjacentRowSuffix"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pieristraightening-evalfiniteroots-incremented-of-adjacentrowsuffix"),
                DeclarationHandle.Create(Module + ".evalFiniteRoots_incremented_of_adjacentRowSuffix"), H("evalFiniteRoots_incremented_of_adjacentRowSuffix"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pieristraightening-raisingpolynomialrows-append-one-eq-incrementedrowroots"),
                DeclarationHandle.Create(Module + ".raisingPolynomialRows_append_one_eq_incrementedRowRoots"), H("raisingPolynomialRows_append_one_eq_incrementedRowRoots"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem)), []));
}
