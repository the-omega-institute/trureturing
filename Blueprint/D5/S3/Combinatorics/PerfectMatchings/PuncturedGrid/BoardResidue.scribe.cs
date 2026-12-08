using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid;

internal sealed class BoardResidueDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/byungoddard2025onehole");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The number of domino tilings with a fixed even white hole in an odd rectangle has an exact residue modulo eight.",
        H("Byun–Goddard Conjecture 2 and the residue modulo eight"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("card-board-matching-mod-eq-eight"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/BoardResidue.card_boardMatching_modEq_eight"),
                H("The exact residue for each even white hole"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For natural p and q and any face index z in Fin p times Fin q, take the integer cast "
                        + "of the natural cardinality of the perfect matching subgraphs of boardGraph z. "
                        + "These are the domino tilings of the board of size "
                        + "(2p + 1) by (2q + 1) with the even white cell at (2i, 2j) removed, where i and j "
                        + "are the two zero-based coordinates of z increased by one. A side of length one admits no such z.")),
                    Paragraph(Text(
                        "If the gcd of p + 1 and q + 1 is two and both i and j are odd, the count is congruent "
                        + "modulo eight to two times the corresponding power of negative one. The exponent is "
                        + "the natural-number quotient of pq minus one by two, with subtraction performed first. "
                        + "In every other case the count is congruent to zero modulo eight.")),
                    Paragraph(Text(
                        "Byun and Goddard ask in Conjecture 2 of arXiv:2502.05918v2, section 3, page 11, "
                        + "whether this count is divisible by four except in some cases when both board dimensions "
                        + "are three modulo four. The exact exceptions have gcd of the incremented board dimensions "
                        + "equal to four and both one-based board coordinates of the hole equal to two modulo four. "
                        + "These counts have residue two or six modulo eight, according as pq is one or three "
                        + "modulo four. All other counts in the conjecture's scope are divisible by eight.")),
                    Paragraph(Text(
                        "The matching count is congruent to twice the sum of squared grounded dual incidence "
                        + "minors modulo eight. Cauchy–Binet evaluates the sum as the Gram determinant. Its "
                        + "matrix is four times the identity minus the punctured face adjacency matrix. "
                        + "Modulo four, bipartiteness reduces its determinant to zero for unequal color "
                        + "classes and to a signed square for equal classes. The deleted adjacency minor "
                        + "over the field with two elements decides whether the square is zero or one modulo four."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("byun-goddard-2025-even-white-hole-divisibility"),
                    ResolutionKind.Proved))),
        []));
}
