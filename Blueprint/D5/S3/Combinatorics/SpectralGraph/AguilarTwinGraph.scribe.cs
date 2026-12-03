using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class AguilarTwinGraphDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/aguilar2020strongly");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Connected twin graphs with simple Laplacian spectrum exist at every order at least seven.",
        H("Aguilar's twin graph conjecture"),
        Blocks(Describe.Lean(
            DescribeId.Create("aguilar-twin-graph-exists"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/SpectralGraph/AguilarTwinGraph.aguilar_twin_graph_exists"),
            H("Every order at least seven admits a twin graph"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("For every natural number n at least seven, there is a connected simple graph "
                    + "on Fin(n) whose real Laplacian characteristic polynomial splits and has distinct roots. "
                    + "The same graph contains the integer part of half of one less than n in pairwise vertex-disjoint twin pairs. "
                    + "Each pair consists of distinct vertices with equal neighborhoods after the other "
                    + "endpoint is removed. Every family of disjoint twin pairs in the witness has size at "
                    + "most that many pairs.")),
                Paragraph(Text("Definition III.1 counts twin pairs in graphs with simple Laplacian spectrum. "
                    + "Overlapping twin pairs would give independent difference eigenvectors with the same "
                    + "eigenvalue, so the count agrees with the maximum size of a disjoint family. "
                    + "Connectedness also follows from simplicity because the zero eigenvalue has "
                    + "multiplicity equal to the number of connected components.")),
                Paragraph(Text("The odd graph doubles a rooted antiregular graph and adds a vertex adjacent "
                    + "to the root pair. The pair-difference labels are distinct. Root-coordinate "
                    + "nonvanishing gives simplicity of the pair-constant quotient and separates its "
                    + "spectrum from the even labels. A determinant congruence modulo four separates "
                    + "the remaining odd label. Coning the odd graph gives the next even order and "
                    + "preserves its twin pairs. The odd graph has connected complement, which excludes "
                    + "the old order from its spectrum and ensures simplicity after coning."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aguilar-2019-twin-graphs"),
                ResolutionKind.Proved)))));
}
