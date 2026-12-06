using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Domination;

internal sealed class LeeLiuFourRowCertificateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A path bound and a repeating construction for four-entry columns.",
        H("Four-row column paths"),
        Blocks(
            Paragraph(Text(
                "Each column has four ternary digits. At each row the preceding column "
                + "and the vertical closed neighbourhood determine a remaining demand. "
                + "The next column must cover that demand coordinatewise. A walk starts "
                + "with a preceding zero column and may end when a following zero column "
                + "covers the final demand.")),
            Paragraph(Text(
                "An appended column of weight w has reduced cost 10w minus 19. Each legal "
                + "edge has nonnegative reduced cost after adding the potential difference, "
                + "and terminal potentials are nonpositive. Summing along a suffix bounds "
                + "its reduced cost from below. For a full walk of reduced cost at most "
                + "8, the initial potential leaves a budget from 0 through 4 and a positive "
                + "rank at most 48. Each step spends its nonnegative adjusted edge cost "
                + "and strictly decreases the remaining positive rank. Thus the walk has "
                + "at most 48 columns. At greater widths the reduced cost is at least 9.")),
            Paragraph(Text(
                "For each width residue modulo 10, a legal prefix and suffix leave room "
                + "for a closed walk of ten columns of weight 19. Repeating the closed "
                + "walk attains the lower bound for every width at least 49.")))));
}
