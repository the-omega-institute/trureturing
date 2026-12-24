using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Domination;

internal sealed class BresarHenningRallGrundyRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Domination/BresarHenningRallGrundyRefutation.";
    private static readonly LibraryNoteRef Question =
        LibraryNoteRef.Create("D5/L/GraphMetrics/bresarhenningrall2016totaldomination");

    private static readonly LibraryNoteRef Vinh =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/vinh2011finitefieldincidence");
    private static readonly LibraryNoteRef Projective =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/dewinterschillewaertverstraete2012incidencefree");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Prime-field incidence graphs have sublinear Grundy total domination number.",
        H("Grundy total domination in bipartite graphs without four-cycles"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("bresar-henning-rall-question-one"),
                DeclarationHandle.Create(Owner + "claim"),
                H("The uniform lower bound in Question 1"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Question),
                Blocks(Paragraph(Text(
                    "Question 1 in §9 of arXiv:1601.07525v1 asks for a positive constant c such that "
                    + "every finite bipartite graph with no four-cycles and minimum degree at least two "
                    + "has Grundy total domination number at least c times its order. In a legal sequence "
                    + "the vertices are distinct, and from the second vertex onward each has an open "
                    + "neighbor outside the earlier neighborhoods. A total dominating sequence also covers "
                    + "every vertex by its open neighborhoods. The parameter is the maximum length "
                    + "of such a sequence."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("bresar-henning-rall-question-one-negative"),
                DeclarationHandle.Create(Owner + "result"),
                H("Prime-field incidence graphs give a negative answer"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Question, Vinh, Projective),
                Blocks(
                    Paragraph(Text(
                        "Use points and nonvertical lines over the field with prime order p. The graph "
                        + "has two parts of size p², degree p everywhere, and no four-cycles. The absence "
                        + "of isolated vertices supplies a witness for the first vertex of a legal sequence.")),
                    Paragraph(Text(
                        "Within each part, split the chosen vertices into a prefix and its suffix. "
                        + "The suffix has distinct fresh neighbors, none adjacent to the prefix. "
                        + "Double counting the first two occupancy moments bounds the product of the two "
                        + "rectangle sizes by p²(p − 1). Splitting both parts in half gives M² ≤ 16p³ "
                        + "for every legal length M, including the attained maximum among total dominating "
                        + "sequences. For each c > 0, any prime p > 4/c² supplies a graph with maximum "
                        + "length strictly below c times its order.")),
                    Paragraph(Text(
                        "Vinh’s 2011 affine incidence estimate already implies the negative answer "
                        + "through the same sequence reduction. Theorem 3 of De Winter, Schillewaert "
                        + "and Verstraete gives an independent implication using projective incidence "
                        + "graphs. The formal proof derives the affine rectangle bound directly."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("bresar-henning-rall-2016-grundy-total-domination"),
                    ResolutionKind.Refuted))), []));
}
