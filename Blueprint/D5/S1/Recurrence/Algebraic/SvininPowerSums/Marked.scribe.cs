using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Algebraic.SvininPowerSums;

internal sealed class SvininPowerSumsMarkedDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceComposition/svinin2018conjectures");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rank-preserving shift counts marked weak tuples and expands the ordered tuple generator.",
        H("Marked weak tuples and ordered power coefficients"),
        Blocks(
            Node("WeakTuples", "Weak tuple carrier",
                "For naturals m and j, these are the monotone functions from Fin j to the integer interval of natural "
                + "values from 1 through m. This gives the paper’s carrier B_{j,jn} at m = jn.", fromLiterature: true),
            Node("lastPoint", "Final shifted position",
                "For natural n and j, the upper bound of the shifted interval is j(n + 1) − 1, with natural subtraction."),
            Node("markedExponent", "Signed power-sum argument",
                "For natural n and j, a weak tuple λ of length j in [1,jn], and a zero-based position i in Fin j, this "
                + "is the integer λᵢ − in.", fromLiterature: true),
            Node("markedLaurent", "Marked tuple polynomial",
                "For natural n and j, sum the Laurent monomial with exponent markedExponent(λ,i) over the weak tuples in "
                + "[1,jn] and all their positions."),
            Node("markedLaurent_eq_sum", "Exact multiplicity at a marked point",
                "For every natural n and j, put L = lastPoint(n,j). The marked Laurent polynomial is the sum over 1 ≤ b "
                + "≤ L and 0 ≤ a < j of z raised to b − (n + 1)a, with coefficient choose(b − 1,a) times choose(L − b,j − "
                + "1 − a). The shift sends λᵢ to λᵢ + i, with zero-based i. Its inverse subtracts the sorted position. At "
                + "mark b with rank a, the points below and above b can be chosen independently.", DescribeRole.Theorem),
            Node("orderedEntryEquiv", "Ordered entries",
                "For natural n, this equivalence between Fin n and the interval [1,n] adds one on the way to the "
                + "interval and subtracts one on the way back."),
            Node("orderedGenerator", "Single-entry polynomial",
                "For natural n, the polynomial over the naturals is the sum of X^(d+1) for d in Fin n. This is the base "
                + "polynomial in Equation (2.1).", fromLiterature: true),
            Node("orderedCoefficient", "Count at a prescribed total",
                "For natural n, r and q, count the ordered r-tuples of digits from Fin n whose digit sum is q. Adding "
                + "one to each digit gives ordered entries in [1,n] with total r + q."),
            Node("coeff_orderedGenerator_pow", "Coefficient as a count",
                "For all natural n, r and q, the coefficient of degree r + q in the rth power of the single-entry "
                + "polynomial equals orderedCoefficient(n,r,q). Expand the product by choosing one monomial per coordinate "
                + "and retain the terms of degree r + q.", DescribeRole.Theorem),
            Node("orderedGenerator_pow_eq_sum_coefficients", "Complete coefficient range",
                "For natural n and r, the rth power of the single-entry polynomial equals the sum of "
                + "orderedCoefficient(n,r,q) times X^(r+q), for 0 ≤ q ≤ r(n − 1). Group the expansion by digit sum. This "
                + "bound includes every ordered tuple.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string declaration, string title, string prose,
        DescribeRole role = DescribeRole.Definition, bool fromLiterature = false) =>
        Describe.Lean(DescribeId.Create("svinin-power-sums-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.WithoutFormula(),
            fromLiterature ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
