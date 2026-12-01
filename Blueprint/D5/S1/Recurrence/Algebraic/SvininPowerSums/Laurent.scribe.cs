using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Algebraic.SvininPowerSums;

internal sealed class SvininPowerSumsLaurentDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceComposition/svinin2018conjectures");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The marked-subset Laurent sum has the same antisymmetric part as the weighted ordered powers.",
        H("The signed Laurent identity"),
        Blocks(
            Node("Laurent", "Laurent ring",
                "The coefficient ring is the integers, and exponents of the Laurent variable z are integers."),
            Node("Q", "Single-entry Laurent polynomial",
                "For natural n, Q(n) is the sum of z powers with exponents 1 through n."),
            Node("R", "Reflected entry polynomial",
                "For natural n, R(n) is Q(n) with inversion z ↦ z⁻¹."),
            Node("H", "Binomially weighted powers",
                "For natural N and m and an integer Laurent polynomial w, H(N,m,w) sums choose(N,q) times w^(m+1−q) over "
                + "0 ≤ q ≤ m."),
            Node("marked", "Signed monomials from marked subsets",
                "For natural n, L and m, sum over 0 ≤ b < L and natural a,c with a + c = m. Each term is choose(b,a) "
                + "times choose(L − 1 − b,c) times the Laurent monomial of exponent b + 1 − (n + 1)a."),
            Node("marked_eq_sum_range", "Antidiagonal as a single range",
                "For every natural n, L and m, the same marked sum runs over 0 ≤ b < L and 0 ≤ a ≤ m, with c set to m − "
                + "a in the summand.", DescribeRole.Theorem),
            Node("signed_marked", "Antisymmetric marked-subset expansion",
                "For all natural n and m set L = (m + 1)n + m. The Laurent polynomial marked(n,L,m) minus its inversion "
                + "equals H(L + 1,m,Q(n)) minus H(L + 1,m,R(n)). The auxiliary coefficient tracks exactly m selected "
                + "points besides the mark. A finite geometric telescoping identity removes the auxiliary variable and "
                + "Pascal’s identity gives the top index L + 1. Reflecting the marked point while interchanging the two "
                + "selection counts sends exponent t to n + 1 − t.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string declaration, string title, string prose,
        DescribeRole role = DescribeRole.Definition, bool fromLiterature = false) =>
        Describe.Lean(DescribeId.Create("svinin-power-sums-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.WithoutFormula(),
            fromLiterature ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
