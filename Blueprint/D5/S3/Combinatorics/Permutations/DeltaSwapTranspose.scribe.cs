using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutations;

internal sealed class DeltaSwapTransposeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permutations/DeltaSwapTranspose.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Lower bounds for the number of delta swaps that transpose a square bit matrix.",
        H("How many delta swaps transpose a bit matrix"),
        Blocks(
            Paragraph(Text(
                "Store an S x S matrix of bits row by row in the cells 0, ..., S*S - 1 of one word, so that the entry in row i and column j has cell i*S + j. "
                + "A delta swap exchanges many pairs of cells at once, but all pairs have the same distance. On a word it costs a few shifts and masks. "
                + "How many delta swaps are needed to transpose the matrix, if the distance and the set of pairs may be chosen freely in every step?")),
            Define("delta-swap", "DeltaSwap", "Delta swap",
                Seq(Forall, Sp, b, InMacro, Sp, M, Comma, Sp, b, Plus, d, Lt, n, Comma, Quad, Sp,
                    Forall, Sp, b, Comma, c, InMacro, Sp, M, Comma, Sp, b, Neq, Sp, c, Sp, Implies, Sp,
                    b, Neq, Sp, c, Plus, d),
                "A delta swap on n cells consists of a shift d, which is a natural number, and a finite set M of natural numbers, the mask. "
                + "The two conditions say that both cells of every pair {b, b + d} exist and that no cell belongs to two pairs. "
                + "An empty mask is allowed. The usual definition also asks for d at least 1. The value d = 0 is harmless, because such a step moves nothing."),
            Define("delta-swap-perm", "swapPerm", "The permutation of a delta swap",
                Seq(Swap(b), Eq, Sp, Begin, Grp(F.Id("cases")),
                    b, Plus, d, Sp, Amp, b, InMacro, Sp, M, RowBreak,
                    b, Minus, d, Sp, Amp, d, Le, Sp, b, Sp, Land, Sp, b, Minus, d, InMacro, Sp, M, RowBreak,
                    b, Sp, Amp, Operatorname, Grp(F.Id("otherwise")),
                    End, Grp(F.Id("cases"))),
                "The content of the cell b moves to the cell given by this formula. In Lean the formula is the function swapCell. The first two cases exclude each other when d is positive, because the pairs are disjoint. "
                + "The map is its own inverse, so it exchanges the contents of b and b + d for each b in M."),
            Define("transposition", "transposition", "The transposition",
                Seq(T, Underscore, Grp(S), Open, i, S, Plus, j, Close, Eq, j, S, Plus, i, Quad, Sp, Open, D(0), Le, Sp, i, Comma, j, Lt, S, Close),
                "The content of row i and column j moves to row j and column i. This map is also its own inverse."),
            Define("antidiagonal", "antidiagonal", "Antidiagonal of a cell",
                Seq(A(Seq(i, S, Plus, j)), Eq, i, Plus, j, Quad, Sp, Open, D(0), Le, Sp, j, Lt, S, Close),
                "In Lean this is the quotient of the cell number by S plus the remainder."),
            Describe.Lean(
                DescribeId.Create("delta-swap-transpose-lower-bounds"),
                DeclarationHandle.Create(Prefix + "delta_swap_transpose_lower_bounds"),
                H("A ternary bound in general and a binary bound along antidiagonals"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here k is any natural number, step t has shift d_t and mask M_t, and delta_t is its permutation of the S*S cells. "
                        + "The hypothesis of the second bound compares the two cells of each pair. Different pairs may lie on different antidiagonals. "
                        + "The bounds hold for every order of the steps, because the list of steps is arbitrary. "
                        + "For S = 1 no swap is needed and both bounds are trivial. In Lean the subtraction is truncated, so S = 0 is allowed as well.")),
                    Paragraph(Text(
                        "First bound. Step t changes the number of the cell that holds a given bit by 0, d_t or -d_t. So after k steps every bit has been displaced by one of at most 3^k integers, "
                        + "the same integers for all bits. Transposition displaces the bit in row i and column j by (j - i)(S - 1), "
                        + "and for S at least 2 these are 2S - 1 different integers.")),
                    Paragraph(Text(
                        "Second bound. Let S be at least 2. Now a bit never leaves its antidiagonal. Neighbouring cells of an antidiagonal differ by S - 1, "
                        + "so a step that moves a bit of the antidiagonal h, where h is at most S - 1, has shift e(S - 1) with e at most h, and it changes the row by e. "
                        + "The bit in row 0 and column h must reach row h. Hence, for every h at most S - 1, those of the numbers e_t = floor(d_t/(S - 1)) that are at most h have sum at least h.")),
                    Paragraph(Text(
                        "Let j(h) be the number of the e_t that are at most h, and let s(h) be their sum. Induction on h shows that s(h) + 1 is at most 2^j(h). "
                        + "Indeed, if m of the e_t are equal to h + 1, then s(h + 1) = s(h) + m(h + 1), and h is at most s(h), "
                        + "so s(h + 1) + 1 is at most (s(h) + 1)(m + 1), which is at most 2^j(h) times 2^m. For h = S - 1 this gives S at most 2^k.")),
                    Paragraph(Text(
                        "The theorem gives lower bounds only. Knuth, The Art of Computer Programming, Volume 4A, Section 7.1.3, Exercise 54, credits to R. W. Gosper "
                        + "a method that reverses all antidiagonals at once with the shifts 2^a (S - 1), where 0 <= a < ceil(log_2 S). It therefore attains the second bound. "
                        + "Whether the condition on the antidiagonals can be dropped is not settled here. A computer search outside Lean found that S <= 2^k also holds without it "
                        + "for S from 2 to 32. Larger S are undecided here. "
                        + "Exercise 49 of the same section uses the count of displacements to bound the number of delta swaps that reverse a word. "
                        + "The exercises were read in the 2008 draft of that section, Pre-Fascicle 1A."))),
                DescribeRole.Theorem))));

    private static readonly Formula b = F.Id("b"), c = F.Id("c"), d = F.Id("d"), i = F.Id("i"), j = F.Id("j"), k = F.Id("k"),
        n = F.Id("n"), t = F.Id("t"), M = F.Id("M"), S = F.Id("S"), T = F.Id("T");

    private static Formula Swap(Formula x) => Seq(DeltaLower, Underscore, Grp(d, Comma, M), Open, x, Close);
    private static Formula Step(Formula index) => Seq(DeltaLower, Underscore, Grp(index));
    private static Formula A(Formula x) => Seq(F.Id("a"), Underscore, Grp(S), Open, x, Close);
    private static Formula At(Formula x, Formula index) => Seq(x, Underscore, Grp(index));

    private static DocumentBlock Define(string id, string declaration, string title, Formula formula, string text) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title),
            StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))),
            DescribeRole.Definition);

    private static Formula Statement() => Disp(new Formula.Aligned([
        Seq(Amp, Step(D(1)), Circ, Cdot, Cdot, Cdot, Circ, Sp, Step(k), Eq, T, Underscore, Grp(S), Sp, Implies),
        Seq(Amp, Quad, Sp, D(2), S, Minus, D(1), Le, Sp, D(3), Caret, Grp(k), Sp, Land),
        Seq(Amp, Quad, Sp, Open, Open, Forall, Sp, t, Comma, Sp, D(1), Le, Sp, t, Le, Sp, k, Comma, Sp,
            Forall, Sp, b, InMacro, Sp, At(M, t), Comma, Sp, A(b), Eq, A(Seq(b, Plus, At(d, t))), Close, Sp, Implies, Sp,
            S, Le, Sp, D(2), Caret, Grp(k), Close),
    ]));
}
