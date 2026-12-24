using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class LevitMandrescuRollerCoasterDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/levitmandrescu2017rollercoaster");
    private static readonly LibraryNoteRef Construction =
        LibraryNoteRef.Create("D5/L/GraphInvariants/cutlerpebody2017maximalclique");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite 1-well-covered graph realizes any prescribed strict order of the independence polynomial coefficients from the ceiling of two thirds of its independence number through the top degree.",
        H("The 1-well-covered Roller-Coaster conjecture"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("levit-mandrescu-conjecture-3-1"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Graph/Polynomials/LevitMandrescuRollerCoaster.result"),
                H("Arbitrary orderings of the upper coefficients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source, Construction),
                Blocks(
                    Paragraph(Text(
                        "For every positive q and each permutation of the inclusive interval from ceiling(2q/3) to q, a finite graph with at least two vertices has independence number q and realizes the permuted strict coefficient order. The graph and each one-vertex deletion are well-covered and have independence number q. Each vertex of the original graph has a neighbor.")),
                    Paragraph(Text(
                        "The condition q > 0 is necessary. Every singleton in a simple graph is independent, so a simple graph with at least two vertices has independence number at least one. "
                        + "[Levit–Mandrescu, arXiv:1612.03736v1, p. 2](https://arxiv.org/pdf/1612.03736v1#page=2)")),
                    Paragraph(Text(
                        "In the Cutler–Pebody compatibility graph, a vertex in part a is a table on the k-element subsets that omit a. Vertices in distinct parts are adjacent when their tables agree on the common inputs. Gluing a clique's entries and extending the resulting table gives a clique on all q parts. For i specified parts the missing inputs are the k-element subsets containing all i parts. Their number is binomial(q−i, k−i) for i at most k and zero for i greater than k. Each assignment on the remaining inputs gives exactly one clique on those parts.")),
                    Paragraph(Text(
                        "The complements of these blocks are well-covered. Join the required numbers of copies and replace each vertex of the join by a two-vertex clique. Projection preserves the size of every independent set. Every fiber still has a representative after a single deletion, so maximality in the original graph or a deletion is equivalent to maximality of the projection. Each independent i-set in the join has exactly 2^i lifts to the full dilation.")),
                    Paragraph(Text(
                        "Assign successive integer targets, separated by one, in the required coefficient order. Divide by 2^i times binomial(q,i) before taking successive differences. The resulting rational differences are nonnegative, and clearing denominators and block sizes gives natural copy counts. In the normalized coefficient, the blocks with k below i contribute the target exactly. The remaining blocks contribute less than one quarter, so all strict comparisons hold. A singleton interval has no strict comparisons and retains the same graph existence requirement."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("levit-mandrescu-2017-one-well-covered-roller-coaster"),
                    ResolutionKind.Proved))),
        []));
}
