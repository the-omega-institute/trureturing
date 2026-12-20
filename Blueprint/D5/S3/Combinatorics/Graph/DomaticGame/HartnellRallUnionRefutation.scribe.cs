using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DomaticGame;

internal sealed class HartnellRallUnionRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Combinatorics/Graph/DomaticGame/HartnellRallUnionRefutation.";

    private static readonly LibraryNoteRef HartnellRall =
        LibraryNoteRef.Create("D5/L/GraphGames/hartnellrall2025domaticgame");

    private static readonly LibraryNoteRef EnglishSwan =
        LibraryNoteRef.Create("D5/L/GraphGames/englishswan2026domatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four ordered domatic game numbers determine neither starter's value on the disjoint union.",
        H("Domatic game numbers of disjoint unions"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("hartnell-rall-four-input-claim"),
                DeclarationHandle.Create(Owner + "claim"),
                H("The four-input question"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(HartnellRall),
                Blocks(
                    Paragraph(Text(
                        "Hartnell and Rall pose the question in §6, Problem 2 on page 11 of "
                        + "arXiv:2508.10754v1 and Problem 6.4 on page 42 of the journal article. "
                        + "They ask for the two game values of a disjoint union from the two values "
                        + "of each component. Fix a starter. A formula for that starter would "
                        + "be one function of four natural numbers. Its inputs, in order, would "
                        + "be the Alice-start and Bob-start values of the first graph followed "
                        + "by the Alice-start and Bob-start values of the second graph. The function "
                        + "must agree with the value of the disjoint union for every pair of nonempty "
                        + "finite simple graphs. The claim asserts that such a function exists "
                        + "for at least one of the two starters.")),
                    Paragraph(Text(
                        "For either starter, both players use the same positive palette. Each turn "
                        + "assigns any palette color permanently to one uncolored vertex anywhere "
                        + "in the graph. Alice wins if the final coloring contains every color in "
                        + "every closed neighborhood. The value for a starter is the largest palette "
                        + "size with which Alice can force this outcome against every legal Bob play."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hartnell-rall-four-input-refuted"),
                DeclarationHandle.Create(Owner + "result"),
                H("Neither starter admits a four-input formula"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(HartnellRall, EnglishSwan),
                Blocks(
                    Paragraph(Text(
                        "In Alice-then-Bob order, the edge has values (1, 2). The triangle "
                        + "and the complete bipartite graph with two parts of size three both "
                        + "have values (2, 2). The edge disjoint from the triangle has values "
                        + "(2, 1), and the edge disjoint from the bipartite graph has values "
                        + "(1, 2). Both pairs have connected components. The same four inputs "
                        + "would have to return two different outputs for Alice-start play and, "
                        + "independently, two different outputs for Bob-start play.")),
                    Paragraph(Text(
                        "The edge caps both union values at two because an endpoint has only "
                        + "two vertices in its closed neighborhood. On an even set paired along "
                        + "edges, the responder can give each pair both colors or copy the first "
                        + "color on each pair. In the triangle union, the starter opens at the "
                        + "one triangle vertex outside the pairing. Alice's opposite-color replies give "
                        + "a covered board when she has the responding role. Bob's same-color "
                        + "replies leave the separate edge monochromatic when he has that role.")),
                    Paragraph(Text(
                        "Hartnell and Rall give the standalone values in preprint Proposition 10 "
                        + "and Theorem 15 (journal Proposition 4.5 and Theorem 5.5). Their "
                        + "perfect-matching strategy in Lemma 3 gives the Bob-start bipartite-union "
                        + "win and supplies the replies after Alice opens in the triangle. Their "
                        + "degree-one parity bounds in Proposition 4(ii)–(iii) give both losing "
                        + "coordinates. These are journal Lemma 3.2 and Proposition 3.3(ii)–(iii).")),
                    Paragraph(Text(
                        "English and Swan give general union lemmas in §4.1 of arXiv:2603.13522v1. "
                        + "At empty overlap and palette two, Lemma 4.4 (B2) on page 13 gives the "
                        + "Bob-start triangle-union loss and Lemma 4.7 (A2) on page 14 gives its "
                        + "Alice-start win. Parts (B1) and (A1) of those lemmas give the Alice-start "
                        + "bipartite-union loss and its Bob-start win, respectively. Theorem 3.2 and Observation "
                        + "3.3 on page 8 establish palette monotonicity. These published strategies and values already imply the two collisions. The formal proof checks "
                        + "all five pairs directly in the imported game model and derives both four-input impossibility statements. Priority for an explicit statement of both negations beyond the reviewed literature remains unverified."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hartnell-rall-2025-domatic-disjoint-union"),
                    ResolutionKind.Refuted))),
        []));
}
