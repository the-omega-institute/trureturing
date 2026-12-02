using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Domination;

internal sealed class HypercubeWellTotalDominationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Hamming/kazemi2026totaldominator");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Kazemi’s Question 6.1 has an affirmative answer. The positive dimensions are one, two, and three.",
        H("Well-totally-dominated hypercubes"),
        Blocks(
            Describe.Lean(DescribeId.Create("hypercube-total-domination"),
                DeclarationHandle.Create(Gid + ".TotalDominates"),
                H("Total domination"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A set totally dominates the graph if every vertex has "
                    + "a neighbor in the set, including each vertex that belongs to the set."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hypercube-minimal-total-domination"),
                DeclarationHandle.Create(Gid + ".MinimalTotalDominates"),
                H("Inclusion-minimal total domination"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A total dominating set is inclusion-minimal if every "
                    + "total dominating subset of it is the whole set."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hypercube-well-total-domination"),
                DeclarationHandle.Create(Gid + ".WellTotallyDominated"),
                H("Well-total domination"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The graph is well-totally-dominated if every pair of "
                    + "inclusion-minimal total dominating sets has equal cardinality."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("kazemi-hypercube-classification"),
                DeclarationHandle.Create(Gid + ".hypercube_wellTotallyDominated_iff"),
                H("Classification in positive dimension"),
                StatementSource.FromAuthor(Disp(Seq(
                    new Formula.Apply(Seq(Operatorname, Grp(F.Id("WTD"))),
                        [Seq(F.Id("Q"), Underscore, Grp(F.Id("d")))]),
                    Sp, Iff, Sp, D(1), Sp, Le, Sp, F.Id("d"), Sp, Le, Sp, D(3)))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every positive integer d, Q has all Boolean "
                        + "d-tuples as vertices, with an edge precisely when two tuples differ "
                        + "in exactly one coordinate. The classification compares all "
                        + "inclusion-minimal total dominating sets in the same cube.")),
                    Paragraph(Text("In dimensions one, two and three, a finite check certifies "
                        + "that all such sets have sizes two, two and four, respectively. It "
                        + "tests all subsets and uses the fact that deleting any single member "
                        + "of an inclusion-minimal total dominating set destroys total domination.")),
                    Paragraph(Text("In every dimension at least four, the first witness set "
                        + "requires even parity on all coordinates except the last. The second "
                        + "requires the first three coordinates to agree. Both totally dominate. "
                        + "In the first set, flipping the last coordinate of a member gives a "
                        + "vertex adjacent to just that member within the set. In the second set, "
                        + "flipping the first coordinate of a member gives such a private neighbor. "
                        + "The two sets occupy one half and one quarter of the cube, respectively.")),
                    Paragraph(Text("The one-dimensional cube gives an affirmative answer to the "
                        + "existential question on page 10."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kazemi-2026-well-totally-dominated-hypercubes"),
                    ResolutionKind.Proved)))));
}
